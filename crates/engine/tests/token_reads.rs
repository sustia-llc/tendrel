//! The reads of the token before a level and before the beliefs, in each configuration: a `run_schedule` on the chain whose token a rule cancels returns `Cancelled`, where the read of the store that follows would return `MissingInput` or `MissingBeliefInput`.

#[macro_use]
mod common;

use std::sync::{Arc, OnceLock};

use anyhow::Context;
use common::{Failures, LIMIT, chain, fv, vf};
use tendrel_engine::{EngineError, Executor, run_schedule};
use tendrel_graph::Schedule;
use tokio::time::timeout;
use tokio_util::sync::CancellationToken;

/// Defines the carrier `$name` over `Exact`. Its `add` and its `mul` give the `Exact` result, and its `mul` with an operand 4 first cancels the token of `$token`. In the chain, 4 is an entry of the table of factor 0 only.
macro_rules! carrier_that_cancels_on_four {
    ($name:ident, $token:ident) => {
        #[derive(Debug, Clone, PartialEq)]
        struct $name(tendrel_core::Exact);

        impl tendrel_core::Semiring for $name {
            fn zero() -> Self {
                Self(<tendrel_core::Exact as tendrel_core::Semiring>::zero())
            }

            fn one() -> Self {
                Self(<tendrel_core::Exact as tendrel_core::Semiring>::one())
            }

            fn add(&self, other: &Self) -> Self {
                Self(<tendrel_core::Exact as tendrel_core::Semiring>::add(
                    &self.0, &other.0,
                ))
            }

            fn mul(&self, other: &Self) -> Self {
                let four = tendrel_core::Exact::from_integer(4.into());
                if self.0 == four || other.0 == four {
                    if let Some(token) = $token.get() {
                        token.cancel();
                    }
                }
                Self(<tendrel_core::Exact as tendrel_core::Semiring>::mul(
                    &self.0, &other.0,
                ))
            }
        }
    };
}

// TK1: the levels `v0→f0`, `f0→v1`, `v1→f0` of the chain. The rule of `f0→v1` cancels the token, and the store holds no `f1→v1`, the input of `v1→f0`. The run reads the token before it reads the inputs of the level of `v1→f0`.
configurations!(
    cancel_comes_before_a_missing_input_ct_pool1,
    cancel_comes_before_a_missing_input_ct_pool4,
    cancel_comes_before_a_missing_input_mt_pool4,
    |config, pool| {
        static TOKEN: OnceLock<CancellationToken> = OnceLock::new();
        carrier_that_cancels_on_four!(CancelOnFour, TOKEN);
        let graph = chain().graph(|entry| CancelOnFour(entry.clone()))?;
        let levels = vec![
            vec![vf(&graph, 0, 0)?],
            vec![fv(&graph, 0, 1)?],
            vec![vf(&graph, 1, 0)?],
        ];
        let executor = Arc::new(Executor::with_num_threads(pool)?);
        let token = CancellationToken::new();
        anyhow::ensure!(
            TOKEN.set(token.clone()).is_ok(),
            "fixture: the token of the test was set before"
        );
        let run = run_schedule(
            Arc::clone(&executor),
            Arc::clone(&graph),
            Schedule::from_levels(levels),
            token.clone(),
        );
        let result = timeout(LIMIT, run)
            .await
            .with_context(|| format!("TK1 {config}: run_schedule has no end within {LIMIT:?}"))?
            .map(|outcome| outcome.message_count());
        let mut failures = Failures::default();
        failures.same(
            &format!("TK1 {config} the token is cancelled after the run"),
            &token.is_cancelled(),
            &true,
        );
        failures.same(
            &format!(
                "TK1 {config} run_schedule on the chain with the levels v0→f0, f0→v1, v1→f0, where the rule of f0→v1 cancels the token and the store holds no f1→v1"
            ),
            &result,
            &Err(EngineError::Cancelled),
        );
        failures.same(
            &format!(
                "TK1 {config} submitted(): 1 job of the index + 1 job of the levels and the beliefs"
            ),
            &executor.submitted(),
            &2,
        );
        failures.finish()
    }
);

// TK2: the levels `v0→f0`, `f0→v1` of the chain. The rule of `f0→v1`, in the last level, cancels the token, and the store holds no `f0→v0`, an input of the belief of variable 0. The run reads the token before it reads the inputs of the beliefs.
configurations!(
    cancel_comes_before_a_missing_belief_input_ct_pool1,
    cancel_comes_before_a_missing_belief_input_ct_pool4,
    cancel_comes_before_a_missing_belief_input_mt_pool4,
    |config, pool| {
        static TOKEN: OnceLock<CancellationToken> = OnceLock::new();
        carrier_that_cancels_on_four!(CancelOnFour, TOKEN);
        let graph = chain().graph(|entry| CancelOnFour(entry.clone()))?;
        let levels = vec![vec![vf(&graph, 0, 0)?], vec![fv(&graph, 0, 1)?]];
        let executor = Arc::new(Executor::with_num_threads(pool)?);
        let token = CancellationToken::new();
        anyhow::ensure!(
            TOKEN.set(token.clone()).is_ok(),
            "fixture: the token of the test was set before"
        );
        let run = run_schedule(
            Arc::clone(&executor),
            Arc::clone(&graph),
            Schedule::from_levels(levels),
            token.clone(),
        );
        let result = timeout(LIMIT, run)
            .await
            .with_context(|| format!("TK2 {config}: run_schedule has no end within {LIMIT:?}"))?
            .map(|outcome| outcome.message_count());
        let mut failures = Failures::default();
        failures.same(
            &format!("TK2 {config} the token is cancelled after the run"),
            &token.is_cancelled(),
            &true,
        );
        failures.same(
            &format!(
                "TK2 {config} run_schedule on the chain with the levels v0→f0, f0→v1, where the rule of f0→v1 cancels the token and the store holds no f0→v0"
            ),
            &result,
            &Err(EngineError::Cancelled),
        );
        failures.same(
            &format!(
                "TK2 {config} submitted(): 1 job of the index + 1 job of the levels and the beliefs"
            ),
            &executor.submitted(),
            &2,
        );
        failures.finish()
    }
);
