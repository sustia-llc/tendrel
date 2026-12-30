//! The streaming run of the filter of a host against `peluang::filter::step`: on `Exact`, 64 observations on a current-thread runtime and on a multi-thread runtime of 2 workers against the chain of peluang; the unrolled chain of 2 to 9 variables from one `run_normalized`; on `f64`, 1000 observations, each posterior within the count of rounded operations of the repo of one exact step; an observation of mass 0; and, on `Exact`, three observations of a model of two hidden values against the belief of the last variable of `HmmModel::to_graph` over each prefix of the observations, with a prior that is one transition before the start vector and with the start vector as the prior.

#[macro_use]
mod common;
mod fast;

use std::sync::Arc;

use anyhow::Context;
use common::{
    Failures, LIMIT, Streamed, emission, emission_g0, filter_model, kernels, prior, q,
    reference_chain, sequence, stream, transition,
};
use fast::{error_exponents, lift, ratio, to_exact, within};
use tendrel_core::Exact;
use tendrel_engine::{EngineError, Executor, StaticScheduler, run_normalized};
use tendrel_graph::{FactorGraph, HmmModel};
use tendrel_host::{FilterEnd, FilterModel, Host, ShutdownReport, StepError};
use tendrel_rules::{RulesError, normalize};
use tokio::time::timeout;
use tokio_util::sync::CancellationToken;

/// The posteriors of a stream in order, or `Err` at the first item that is `Err`.
fn beliefs<P: Clone>(streamed: &Streamed<P>) -> anyhow::Result<Vec<(usize, Vec<P>)>> {
    streamed
        .items
        .iter()
        .map(|item| match item {
            Ok(posterior) => Ok((posterior.index, posterior.belief.clone())),
            Err(error) => Err(anyhow::anyhow!("observed Err({error:?}), expected Ok")),
        })
        .collect()
}

/// `shutdown_within(LIMIT)` of `host` under `timeout(LIMIT + LIMIT)`, checked against `drained: true, remaining: 0`.
async fn drained(failures: &mut Failures, what: &str, host: &Host) -> anyhow::Result<()> {
    let report = timeout(LIMIT + LIMIT, host.shutdown_within(LIMIT))
        .await
        .with_context(|| format!("{what}: shutdown_within(LIMIT) has no end"))?;
    failures.same(
        &format!("{what} shutdown_within(LIMIT) after the stream"),
        &report,
        &ShutdownReport {
            drained: true,
            remaining: 0,
        },
    );
    Ok(())
}

/// PF1 on one runtime: 64 posteriors of the stream on `Exact` against the chain of peluang.
async fn exact_chain(config: &str) -> anyhow::Result<()> {
    const N: usize = 64;
    let host = Host::new(Arc::new(Executor::with_num_threads(2)?));
    let observations = sequence(N);
    let expected = reference_chain(&observations)?;
    let streamed = stream(
        &format!("PF1 {config}"),
        &host,
        filter_model(Exact::clone, 2, &emission())?,
        4,
        observations,
    )
    .await?;
    let mut failures = Failures::default();
    failures.same(
        &format!("PF1 {config} end of the task"),
        &streamed.end,
        &FilterEnd::InputClosed { steps: N },
    );
    failures.same(
        &format!("PF1 {config} item count"),
        &streamed.items.len(),
        &N,
    );
    let early: anyhow::Result<()> = async {
        let observed = beliefs(&streamed)?;
        let mut differing = Vec::new();
        for (t, (index, belief)) in observed.iter().enumerate() {
            if *index != t || expected.get(t) != Some(belief) {
                differing.push((t, *index));
            }
        }
        failures.same(
            &format!(
                "PF1 {config} (position, index) of each posterior that differs from the chain of peluang"
            ),
            &differing,
            &vec![],
        );
        if let (Some((_, first)), Some(reference)) = (observed.first(), expected.first()) {
            failures.record(&format!("PF1 {config} posterior 0"), first);
            failures.record(&format!("PF1 {config} peluang state 0"), reference);
        }
        drained(&mut failures, &format!("PF1 {config}"), &host).await
    }
    .await;
    failures.finish_after(early)
}

#[tokio::test(flavor = "current_thread")]
async fn exact_chain_ct() -> anyhow::Result<()> {
    exact_chain("ct").await
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn exact_chain_mt2() -> anyhow::Result<()> {
    exact_chain("mt2").await
}

/// The unrolled chain of `len + 1` variables `v_0..v_len` over `Exact`: the prior on `v_0`; for each `k` from 1 to `len`, `f` on `(v_{k-1}, v_k)` and column `observations[k - 1]` of `g` on `v_k`.
fn unrolled(len: usize, observations: &[usize]) -> anyhow::Result<FactorGraph<Exact>> {
    let g = emission();
    let mut factors = vec![(vec![0], prior())];
    for k in 1..=len {
        let y = *observations
            .get(k - 1)
            .ok_or_else(|| anyhow::anyhow!("no observation {}", k - 1))?;
        factors.push((vec![k - 1, k], transition()));
        factors.push((vec![k], (0..3).map(|x| g[x * 2 + y].clone()).collect()));
    }
    Ok(FactorGraph::new(vec![3; len + 1], factors)?)
}

/// PF3: for `len` from 1 to 8, the belief of `v_len` of the unrolled chain from one `run_normalized` against the streamed posterior `len - 1`. The observation at stream index `i` is the evidence at `v_{i+1}`, and the prior is on `v_0`.
#[tokio::test(flavor = "current_thread")]
async fn unrolled_chain_agrees() -> anyhow::Result<()> {
    const N: usize = 8;
    let executor = Arc::new(Executor::with_num_threads(2)?);
    let host = Host::new(Arc::clone(&executor));
    let observations = sequence(N);
    let streamed = stream(
        "PF3",
        &host,
        filter_model(Exact::clone, 2, &emission())?,
        4,
        observations.clone(),
    )
    .await?;
    let observed = beliefs(&streamed)?;
    let mut failures = Failures::default();
    failures.same("PF3 item count", &observed.len(), &N);
    let early: anyhow::Result<()> = async {
        for len in 1..=N {
            let graph = Arc::new(unrolled(len, &observations)?);
            let outcome = timeout(
                LIMIT,
                run_normalized(
                    Arc::clone(&executor),
                    graph,
                    StaticScheduler,
                    CancellationToken::new(),
                ),
            )
            .await
            .with_context(|| {
                format!(
                    "PF3: run_normalized on the chain of {} variables has no end",
                    len + 1
                )
            })?
            .with_context(|| {
                format!("PF3: run_normalized on the chain of {} variables", len + 1)
            })?;
            let last = outcome.beliefs().get(len).cloned();
            let posterior = observed
                .get(len - 1)
                .map(|(index, belief)| (*index, belief.clone()));
            failures.same(
                &format!(
                    "PF3 (index, belief) of streamed posterior {} against the belief of v_{len} of the chain of {} variables",
                    len - 1,
                    len + 1
                ),
                &posterior,
                &last.map(|belief| (len - 1, belief)),
            );
        }
        drained(&mut failures, "PF3", &host).await
    }
    .await;
    failures.finish_after(early)
}

/// The posteriors of the stream of the `FilterModel` with `prior` and with the transition and the emission of `model`, over `observations`, in order. It is `Err` when an item is `Err`, when the index of a posterior is not its position, and when the task does not end with `InputClosed` after each observation. The text of an error of `stream` starts with `what`.
async fn filtered(
    what: &str,
    host: &Host,
    model: &HmmModel<Exact>,
    prior: Vec<Exact>,
    observations: &[usize],
) -> anyhow::Result<Vec<Vec<Exact>>> {
    let filter = Arc::new(FilterModel::new(
        model.states(),
        model.symbols(),
        prior,
        model.transition().to_vec(),
        model.emission().to_vec(),
    )?);
    let streamed = stream(what, host, filter, 4, observations.to_vec()).await?;
    let expected = FilterEnd::InputClosed {
        steps: observations.len(),
    };
    anyhow::ensure!(
        streamed.end == expected,
        "the end of the task of the filter: observed {:?}, expected {expected:?}",
        streamed.end
    );
    let mut posteriors = Vec::with_capacity(observations.len());
    for (position, (index, belief)) in beliefs(&streamed)?.into_iter().enumerate() {
        anyhow::ensure!(
            index == position,
            "the posterior at the position {position}: observed the index {index}, expected {position}"
        );
        posteriors.push(belief);
    }
    Ok(posteriors)
}

/// PO1: a model of two hidden values with the start vector `p0 = (3/5, 2/5)`, over the observations `[0, 1, 0]`. With the prior `q = (4/5, 1/5)`, for which `q` times the transition is `p0`, posterior `t` of the stream is the belief of the last variable of `to_graph` over the observations `0..=t`. With the prior `p0`, posterior 2 is `(1197/2218, 1021/2218)`.
#[tokio::test(flavor = "current_thread")]
async fn orders_are_one_transition_apart() -> anyhow::Result<()> {
    let executor = Arc::new(Executor::with_num_threads(2)?);
    let host = Host::new(Arc::clone(&executor));
    let model = HmmModel::new(
        2,
        2,
        vec![q(3, 5), q(2, 5)],
        vec![q(7, 10), q(3, 10), q(1, 5), q(4, 5)],
        vec![q(9, 10), q(1, 10), q(3, 10), q(7, 10)],
    )?;
    let observations = [0, 1, 0];
    let before = vec![q(4, 5), q(1, 5)];
    let mut failures = Failures::default();
    let stepped: Vec<Exact> = (0..2)
        .map(|x| &before[0] * &model.transition()[x] + &before[1] * &model.transition()[2 + x])
        .collect();
    failures.same(
        "PO1 the prior (4/5, 1/5) times the transition, against the start vector",
        &stepped.as_slice(),
        &model.start(),
    );
    let early: anyhow::Result<()> = async {
        let shifted = filtered(
            "PO1 the prior (4/5, 1/5)",
            &host,
            &model,
            before,
            &observations,
        )
        .await?;
        failures.same(
            "PO1 the posteriors of the prior (4/5, 1/5)",
            &shifted,
            &vec![
                vec![q(9, 11), q(2, 11)],
                vec![q(67, 368), q(301, 368)],
                vec![q(3213, 5822), q(2609, 5822)],
            ],
        );
        let mut last = None;
        for t in 0..observations.len() {
            let graph = Arc::new(model.to_graph(&observations[..=t])?);
            let outcome = timeout(
                LIMIT,
                run_normalized(
                    Arc::clone(&executor),
                    graph,
                    StaticScheduler,
                    CancellationToken::new(),
                ),
            )
            .await
            .with_context(|| {
                format!(
                    "PO1: run_normalized on to_graph over {} observation(s) has no end",
                    t + 1
                )
            })?
            .with_context(|| {
                format!(
                    "PO1: run_normalized on to_graph over {} observation(s)",
                    t + 1
                )
            })?;
            last = outcome.beliefs().last().cloned();
            failures.same(
                &format!(
                    "PO1 posterior {t} of the prior (4/5, 1/5) against the belief of the last of the {} variable(s) of to_graph",
                    t + 1
                ),
                &shifted.get(t).cloned(),
                &last,
            );
        }
        failures.same(
            "PO1 the belief of the last variable of to_graph over the three observations",
            &last,
            &Some(vec![q(3213, 5822), q(2609, 5822)]),
        );
        let unshifted = filtered(
            "PO1 the prior (3/5, 2/5)",
            &host,
            &model,
            model.start().to_vec(),
            &observations,
        )
        .await?;
        failures.same(
            "PO1 posterior 2 of the prior (3/5, 2/5)",
            &unshifted.get(2).cloned(),
            &Some(vec![q(1197, 2218), q(1021, 2218)]),
        );
        drained(&mut failures, "PO1", &host).await
    }
    .await;
    failures.finish_after(early)
}

/// PF4: 1000 posteriors of the stream on `f64`. Each posterior `t` is checked against `peluang::filter::step` over `Exact` from `normalize` of the exact value of the `f64` posterior `t - 1` (of the lifted prior at `t` = 0), each entry within `2 * E + c + 1` rounded operations, with `E` the count of `error_exponents(step graph, 1)` for x and `c` = 3.
#[tokio::test(flavor = "current_thread")]
async fn f64_steps_within_the_rule() -> anyhow::Result<()> {
    const N: usize = 1000;
    let host = Host::new(Arc::new(Executor::with_num_threads(2)?));
    let observations = sequence(N);
    let streamed = stream(
        "PF4",
        &host,
        filter_model(lift, 2, &emission())?,
        16,
        observations.clone(),
    )
    .await?;
    let observed = beliefs(&streamed)?;
    let shape = FactorGraph::new(
        vec![3, 3],
        vec![
            (vec![0], vec![0.0; 3]),
            (vec![0, 1], vec![0.0; 9]),
            (vec![1], vec![0.0; 3]),
        ],
    )?;
    let exponent = *error_exponents(&shape, 1)?
        .get(1)
        .ok_or_else(|| anyhow::anyhow!("error_exponents has no variable 1"))?;
    let bound = 2 * exponent + 3 + 1;
    let (_, f, g) = kernels(2, emission())?;
    let mut previous: Vec<Exact> = prior()
        .iter()
        .map(|x| to_exact(lift(x)))
        .collect::<Option<_>>()
        .ok_or_else(|| anyhow::anyhow!("a lifted prior entry has no exact value"))?;
    let mut failures = Failures::default();
    failures.record("PF4 E of x in the step graph, extra 1", &exponent);
    failures.record("PF4 bound 2 * E + c + 1", &bound);
    failures.same("PF4 item count", &observed.len(), &N);
    let mut outside = Vec::new();
    let mut greatest: (f64, usize) = (0.0, 0);
    let early: anyhow::Result<()> = async {
        for (t, (index, belief)) in observed.iter().enumerate() {
            anyhow::ensure!(
                *index == t,
                "PF4 posterior at position {t}: observed index {index}, expected {t}"
            );
            let normalized = normalize(&previous).map_err(|error| {
                anyhow::anyhow!(
                    "PF4 normalize of the exact value of the f64 posterior before position {t}: observed Err({error:?}) on {previous:?}, expected Ok"
                )
            })?;
            let state =
                peluang::kernel::Kernel::state(peluang::finset::FinObj::new(3), normalized)?;
            let stepped = peluang::filter::step(&state, &f, &g, observations[t])?;
            let reference = stepped
                .column(0)
                .ok_or_else(|| anyhow::anyhow!("a state has no column 0"))?;
            for x in 0..3 {
                let fast = belief[x];
                if !within(fast, &reference[x], bound) {
                    outside.push((t, x));
                }
                if let Some(r) = ratio(fast, &reference[x])
                    && r > greatest.0
                {
                    greatest = (r, t);
                }
            }
            previous = belief
                .iter()
                .map(|&x| to_exact(x))
                .collect::<Option<_>>()
                .ok_or_else(|| {
                    anyhow::anyhow!("PF4 posterior {t} has an entry with no exact value")
                })?;
        }
        Ok(())
    }
    .await;
    failures.record(
        "PF4 greatest (ratio in 2^-52 of the exact value, t) against the exact step from the f64 posterior before",
        &greatest,
    );
    failures.same(
        &format!(
            "PF4 (t, x) of each entry outside {bound} * 2^-52 of the exact step from the f64 posterior before (first 10)"
        ),
        &outside.iter().take(10).copied().collect::<Vec<_>>(),
        &vec![],
    );
    failures.same(
        "PF4 count of entries outside the bound of the exact step from the f64 posterior before",
        &outside.len(),
        &0,
    );
    if let Err(error) = drained(&mut failures, "PF4", &host).await {
        failures.error("PF4 the shutdown of the host", &error);
    }
    failures.finish_after(early)
}

/// PZ1: the observations `[0, 2, 0]` with `g0`, against `peluang::filter::step` at observation 2.
#[tokio::test(flavor = "current_thread")]
async fn zero_mass_observation() -> anyhow::Result<()> {
    let host = Host::new(Arc::new(Executor::with_num_threads(2)?));
    let (prior_state, f, g0) = kernels(3, emission_g0())?;
    let after_first = peluang::filter::step(&prior_state, &f, &g0, 0)?;
    let peluang_at_two = peluang::filter::step(&after_first, &f, &g0, 2)?;
    let streamed = stream(
        "PZ1",
        &host,
        filter_model(Exact::clone, 3, &emission_g0())?,
        4,
        vec![0, 2, 0],
    )
    .await?;
    let mut failures = Failures::default();
    let third = Exact::new(1.into(), 3.into());
    failures.same(
        "PZ1 peluang step at observation 2 of g0",
        &peluang_at_two.column(0).map(<[Exact]>::to_vec),
        &Some(vec![third.clone(), third.clone(), third]),
    );
    failures.same("PZ1 item count", &streamed.items.len(), &2);
    let early: anyhow::Result<()> = async {
        let first = after_first
            .column(0)
            .map(<[Exact]>::to_vec)
            .ok_or_else(|| anyhow::anyhow!("a state has no column 0"))?;
        failures.same(
            "PZ1 item 0",
            &streamed.items.first().cloned(),
            &Some(Ok(tendrel_host::Posterior {
                index: 0,
                belief: first,
            })),
        );
        let second = streamed.items.get(1);
        failures.record("PZ1 item 1", &second);
        if let Some(Err(error)) = second {
            failures.record("PZ1 item 1 text", &error.to_string());
        }
        let is_zero_sum = matches!(
            second,
            Some(Err(StepError::Run {
                index: 1,
                source: EngineError::Rule {
                    source: RulesError::ZeroSum,
                    ..
                },
            }))
        );
        failures.same(
            "PZ1 item 1 is Err(Run { index: 1, Rule { ZeroSum } })",
            &is_zero_sum,
            &true,
        );
        failures.same(
            "PZ1 end of the task",
            &streamed.end,
            &FilterEnd::StepFailed { steps: 1 },
        );
        drained(&mut failures, "PZ1", &host).await
    }
    .await;
    failures.finish_after(early)
}
