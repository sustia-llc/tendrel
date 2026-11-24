//! The witnesses of the two elimination rows: the star with variable 0 eliminated, and the indicator chain with variable 1 eliminated.

use tendrel_core::Exact;
use tendrel_graph::FactorGraph;
use tendrel_rules::{brute_force_marginal, factor_to_variable};

use crate::fixtures::{Report, fac, indicator_chain, q, star, var};

fn table<R: Clone>(graph: &FactorGraph<R>, index: usize) -> anyhow::Result<Vec<R>> {
    Ok(graph
        .table(fac(graph, index)?)
        .ok_or_else(|| anyhow::anyhow!("fixture graph has no table {index}"))?
        .to_vec())
}

/// THEOREM_MAP: Tendrel.FactorGraph.marginal_eliminate
#[test]
fn marginal_eliminate_on_the_star() -> anyhow::Result<()> {
    let g = star()?;
    let unit2 = [q(1, 1), q(1, 1)];
    let expected = [
        vec![q(4959, 40), q(4760, 9)],
        vec![q(2743, 72), q(961, 60), q(2395, 4)],
        vec![q(13493, 90), q(60353, 120)],
    ];
    let mut report = Report::default();
    let table0 = factor_to_variable(&g, fac(&g, 0)?, var(&g, 1)?, &[&unit2]);
    report.value(
        "star, the table of factor 0 of the eliminated graph, f0→v1 with the unit message",
        &table0,
        &[q(3, 1), q(7, 1)],
    );
    if let Ok(table0) = table0 {
        let eliminated: FactorGraph<Exact> = FactorGraph::new(
            vec![2, 3, 2],
            vec![
                (vec![0], table0),
                (vec![1, 0], table(&g, 1)?),
                (vec![0, 2], table(&g, 2)?),
            ],
        )?;
        for (variable, expected) in expected.iter().enumerate() {
            let observed = brute_force_marginal(&eliminated, var(&eliminated, variable)?);
            report.value(
                &format!("eliminated star, variable {variable}, against the hand value"),
                &observed,
                expected,
            );
            let of_star = brute_force_marginal(&g, var(&g, variable + 1)?)?;
            report.value(
                &format!(
                    "eliminated star, variable {variable}, against the star at variable {}",
                    variable + 1
                ),
                &observed,
                &of_star,
            );
        }
    }
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.marginal_eliminate_chain_one_ne
#[test]
fn eliminate_of_a_variable_in_two_scopes() -> anyhow::Result<()> {
    let g = indicator_chain()?;
    let unit2 = [q(1, 1), q(1, 1)];
    let mut report = Report::default();
    let table0 = factor_to_variable(&g, fac(&g, 0)?, var(&g, 0)?, &[&unit2]);
    report.value(
        "indicator chain, the table of factor 0 of the eliminated graph, f0→v0 with the unit message",
        &table0,
        &[q(1, 1), q(1, 1)],
    );
    let table1 = factor_to_variable(&g, fac(&g, 1)?, var(&g, 2)?, &[&unit2]);
    report.value(
        "indicator chain, the table of factor 1 of the eliminated graph, f1→v2 with the unit message",
        &table1,
        &[q(1, 1), q(1, 1)],
    );
    if let (Ok(table0), Ok(table1)) = (table0, table1) {
        let eliminated: FactorGraph<Exact> =
            FactorGraph::new(vec![2, 2], vec![(vec![0], table0), (vec![1], table1)])?;
        report.value(
            "eliminated indicator chain, variable 0",
            &brute_force_marginal(&eliminated, var(&eliminated, 0)?),
            &[q(2, 1), q(2, 1)],
        );
    }
    report.value(
        "indicator chain, variable 0",
        &brute_force_marginal(&g, var(&g, 0)?),
        &[q(1, 1), q(1, 1)],
    );
    report.finish();
    Ok(())
}
