//! The witnesses of the six joint rows. `joint_of_the_chain` holds `brute_force_joint` of the chain against hand values, its sum and the sum of `brute_force_marginal` at each variable against `566/105`, `normalize` of it against hand values, column 0 of the state that `Kernel::state` of peluang builds from the normalised weights, and the error of `Kernel::state` on the weights before the division. `joint_of_the_kernel_chain` holds `brute_force_joint` of the kernel chain against hand values, its sum against 1, and the state that `Kernel::state` builds from it against a composite of peluang: the state of factor 0, then the copy of the second object and the kernel of factor 1 beside the identity of the first object. `joint_of_a_total_of_zero` holds `brute_force_joint` of the chain of zeros and ones against eight zeros, its sum against 0, and `normalize` of it against `ZeroSum`. `sum_of_each_marginal_is_the_total` holds, on the chain, T3 and the kernel chain, the sum of `brute_force_joint` against a hand total, and the sum of `brute_force_marginal` at each variable against that hand total and against the sum of `brute_force_joint`. `total_of_the_kernel_chain_is_one` holds column 0 of the state that `Kernel::state` builds from the table of factor 0 of the kernel chain, the two columns of the kernel that `Kernel::new` builds from the table of factor 1, and the sum of `brute_force_joint` against 1. `total_of_the_chain_of_ones` holds the sum of `brute_force_joint` of the chain of ones against 8.

use peluang::finset::FinObj;
use peluang::kernel::Kernel;
use peluang::markov::Compose;
use tendrel_core::Exact;
use tendrel_graph::FactorGraph;
use tendrel_rules::{RulesError, brute_force_joint, brute_force_marginal, normalize};

use crate::common::{Report, chain, fac, ints, q, t3, var};
use crate::fixtures::{chain_of_ones, chain_of_zeros_and_ones, joint_object, kernel_chain, sum_of};

/// Column `x` of `kernel`, or a text that says why there is none.
fn column(
    kernel: &Result<Kernel<Exact>, peluang::error::Error>,
    x: usize,
) -> Result<Vec<Exact>, String> {
    match kernel {
        Ok(kernel) => kernel
            .column(x)
            .map(<[Exact]>::to_vec)
            .ok_or_else(|| format!("the kernel has no column {x}")),
        Err(error) => Err(format!("the kernel is Err({error:?})")),
    }
}

/// The table of the factor at the position `index` of `graph`.
fn table(graph: &FactorGraph<Exact>, index: usize) -> anyhow::Result<Vec<Exact>> {
    let factor = fac(graph, index)?;
    graph
        .table(factor)
        .map(<[Exact]>::to_vec)
        .ok_or_else(|| anyhow::anyhow!("fixture graph has no table of factor {index}"))
}

/// THEOREM_MAP: Tendrel.FactorGraph.joint_mass
#[test]
fn joint_of_the_chain() -> anyhow::Result<()> {
    let g = chain()?;
    let ids = [var(&g, 0)?, var(&g, 1)?, var(&g, 2)?];
    let object = joint_object(&g)?;
    let weights = vec![
        q(1, 2),
        q(1, 3),
        q(2, 5),
        q(2, 7),
        q(3, 2),
        q(1, 1),
        q(4, 5),
        q(4, 7),
    ];
    let over_the_total = vec![
        q(105, 1132),
        q(35, 566),
        q(21, 283),
        q(15, 283),
        q(315, 1132),
        q(105, 566),
        q(42, 283),
        q(30, 283),
    ];
    let total = [q(566, 105)];
    let mut report = Report::default();
    let joint = brute_force_joint(&g);
    report.value("chain, brute_force_joint", &joint, &weights);
    report.value(
        "chain, sum of brute_force_joint, as a list of one entry",
        &sum_of(&joint),
        &total,
    );
    for (variable, id) in ids.into_iter().enumerate() {
        report.value(
            &format!(
                "chain, variable {variable}, sum of brute_force_marginal, as a list of one entry"
            ),
            &sum_of(&brute_force_marginal(&g, id)),
            &total,
        );
    }
    let normalized = joint.clone().and_then(|values| normalize(&values));
    report.value(
        "chain, normalize of brute_force_joint",
        &normalized,
        &over_the_total,
    );
    if let Ok(values) = &normalized {
        report.values(
            "chain, column 0 of Kernel::state on normalize of brute_force_joint",
            &column(&Kernel::state(object.clone(), values.clone()), 0),
            &over_the_total,
        );
    }
    if let Ok(values) = &joint {
        let observed = Kernel::state(object, values.clone())
            .map(|_| "a state")
            .map_err(|error| format!("{error:?}"));
        report.same(
            "chain, Kernel::state on brute_force_joint, with the error as its debug text",
            &observed,
            &Err("NotNormalized { input: 0 }".to_owned()),
        );
    }
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.joint_chain_of_hom
#[test]
fn joint_of_the_kernel_chain() -> anyhow::Result<()> {
    let g = kernel_chain()?;
    let object = joint_object(&g)?;
    let (a, b, c) = (FinObj::new(2), FinObj::new(2), FinObj::new(2));
    let p = Kernel::state(a.tensor(&b)?, table(&g, 0)?)?;
    let k = Kernel::new(b.clone(), c, table(&g, 1)?)?;
    let copy_then_k = Kernel::copy(&b)?.compose(&Kernel::whisker_left(&b, &k)?)?;
    let composite = p.compose(&Kernel::whisker_left(&a, &copy_then_k)?)?;
    let hand = vec![
        q(1, 24),
        q(1, 12),
        q(3, 32),
        q(1, 32),
        q(1, 12),
        q(1, 6),
        q(3, 8),
        q(1, 8),
    ];
    let mut report = Report::default();
    let joint = brute_force_joint(&g);
    report.value("kernel chain, brute_force_joint", &joint, &hand);
    report.value(
        "kernel chain, sum of brute_force_joint, as a list of one entry",
        &sum_of(&joint),
        &ints(&[1]),
    );
    report.values(
        "kernel chain, column 0 of the composite of peluang",
        &column(&Ok(composite.clone()), 0),
        &hand,
    );
    if let Ok(values) = &joint {
        let state = Kernel::state(object, values.clone());
        report.values(
            "kernel chain, column 0 of Kernel::state on brute_force_joint",
            &column(&state, 0),
            &hand,
        );
        if let Ok(state) = &state {
            report.same(
                "kernel chain, Kernel::state on brute_force_joint, against the composite of peluang",
                state,
                &composite,
            );
        }
    }
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.total_chain_zero_eq_zero
#[test]
fn joint_of_a_total_of_zero() -> anyhow::Result<()> {
    let g = chain_of_zeros_and_ones()?;
    let mut report = Report::default();
    let joint = brute_force_joint(&g);
    report.value(
        "chain of zeros and ones, brute_force_joint",
        &joint,
        &ints(&[0, 0, 0, 0, 0, 0, 0, 0]),
    );
    report.value(
        "chain of zeros and ones, sum of brute_force_joint, as a list of one entry",
        &sum_of(&joint),
        &ints(&[0]),
    );
    report.error(
        "chain of zeros and ones, normalize of brute_force_joint",
        &joint.and_then(|values| normalize(&values)),
        &RulesError::ZeroSum,
    );
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.FactorGraph.sum_marginal
#[test]
fn sum_of_each_marginal_is_the_total() -> anyhow::Result<()> {
    let fixtures = [
        ("chain", chain()?, 3usize, [q(566, 105)]),
        ("T3", t3()?, 4, [q(1462, 1)]),
        ("kernel chain", kernel_chain()?, 3, [q(1, 1)]),
    ];
    let mut report = Report::default();
    for (name, graph, variable_count, hand) in &fixtures {
        let total = sum_of(&brute_force_joint(graph));
        report.value(
            &format!("{name}, sum of brute_force_joint, as a list of one entry"),
            &total,
            hand,
        );
        report.same(
            &format!("{name}, count of variables"),
            &graph.variables().count(),
            variable_count,
        );
        for id in graph.variables() {
            let what = format!(
                "{name}, variable {}, sum of brute_force_marginal, as a list of one entry",
                id.index()
            );
            let of_marginal = sum_of(&brute_force_marginal(graph, id));
            report.value(&what, &of_marginal, hand);
            if let Ok(total) = &total {
                report.value(
                    &format!("{what}, against the sum of brute_force_joint"),
                    &of_marginal,
                    total,
                );
            }
        }
    }
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.total_chain_of_hom
#[test]
fn total_of_the_kernel_chain_is_one() -> anyhow::Result<()> {
    let g = kernel_chain()?;
    let (a, b, c) = (FinObj::new(2), FinObj::new(2), FinObj::new(2));
    let p = Kernel::state(a.tensor(&b)?, table(&g, 0)?);
    let k = Kernel::new(b, c, table(&g, 1)?);
    let mut report = Report::default();
    report.values(
        "kernel chain, column 0 of Kernel::state on the table of factor 0",
        &column(&p, 0),
        &[q(1, 8), q(1, 8), q(1, 4), q(1, 2)],
    );
    report.values(
        "kernel chain, column 0 of Kernel::new on the table of factor 1",
        &column(&k, 0),
        &[q(1, 3), q(2, 3)],
    );
    report.values(
        "kernel chain, column 1 of Kernel::new on the table of factor 1",
        &column(&k, 1),
        &[q(3, 4), q(1, 4)],
    );
    report.value(
        "kernel chain, sum of brute_force_joint, as a list of one entry",
        &sum_of(&brute_force_joint(&g)),
        &ints(&[1]),
    );
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.total_chain_one_ne_one
#[test]
fn total_of_the_chain_of_ones() -> anyhow::Result<()> {
    let g = chain_of_ones()?;
    let mut report = Report::default();
    report.value(
        "chain of ones, sum of brute_force_joint, as a list of one entry",
        &sum_of(&brute_force_joint(&g)),
        &ints(&[8]),
    );
    report.finish();
    Ok(())
}
