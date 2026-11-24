//! The witnesses of the two elimination rows: the star with variable 0 eliminated, and the indicator chain with variable 1 eliminated.

use tendrel_core::Exact;
use tendrel_graph::{FactorGraph, GraphError};
use tendrel_rules::{brute_force_marginal, factor_to_variable};

use crate::common::{Report, fac, q, star, var};
use crate::fixtures::indicator_chain;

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
    let (f0, v1) = (fac(&g, 0)?, var(&g, 1)?);
    let star_variables = [v1, var(&g, 2)?, var(&g, 3)?];
    let (table1, table2) = (table(&g, 1)?, table(&g, 2)?);
    let unit2 = [q(1, 1), q(1, 1)];
    let expected = [
        vec![q(4959, 40), q(4760, 9)],
        vec![q(2743, 72), q(961, 60), q(2395, 4)],
        vec![q(13493, 90), q(60353, 120)],
    ];
    let table0 = factor_to_variable(&g, f0, v1, &[&unit2]);
    let built: Option<Result<FactorGraph<Exact>, GraphError>> = match &table0 {
        Ok(table0) => Some(FactorGraph::new(
            vec![2, 3, 2],
            vec![
                (vec![0], table0.clone()),
                (vec![1, 0], table1),
                (vec![0, 2], table2),
            ],
        )),
        Err(_) => None,
    };
    let eliminated = match &built {
        Some(Ok(graph)) => Some((graph, [var(graph, 0)?, var(graph, 1)?, var(graph, 2)?])),
        _ => None,
    };
    let mut report = Report::default();
    report.value(
        "star, the table of factor 0 of the eliminated graph, f0→v1 with the unit message",
        &table0,
        &[q(3, 1), q(7, 1)],
    );
    if let Some(built) = &built {
        report.built("the eliminated star", built);
    }
    if let Some((eliminated, variables)) = &eliminated {
        for (variable, expected) in expected.iter().enumerate() {
            let observed = brute_force_marginal(eliminated, variables[variable]);
            report.value(
                &format!("eliminated star, variable {variable}, against the hand value"),
                &observed,
                expected,
            );
            let of_star = brute_force_marginal(&g, star_variables[variable]);
            report.value(
                &format!("star, variable {}, against the hand value", variable + 1),
                &of_star,
                expected,
            );
            if let Ok(of_star) = &of_star {
                report.value(
                    &format!(
                        "eliminated star, variable {variable}, against the star at variable {}",
                        variable + 1
                    ),
                    &observed,
                    of_star,
                );
            }
        }
    }
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.marginal_eliminate_chain_one_ne
#[test]
fn eliminate_of_a_variable_in_two_scopes() -> anyhow::Result<()> {
    let g = indicator_chain()?;
    let (f0, f1) = (fac(&g, 0)?, fac(&g, 1)?);
    let (v0, v2) = (var(&g, 0)?, var(&g, 2)?);
    let unit2 = [q(1, 1), q(1, 1)];
    let table0 = factor_to_variable(&g, f0, v0, &[&unit2]);
    let table1 = factor_to_variable(&g, f1, v2, &[&unit2]);
    let built: Option<Result<FactorGraph<Exact>, GraphError>> = match (&table0, &table1) {
        (Ok(table0), Ok(table1)) => Some(FactorGraph::new(
            vec![2, 2],
            vec![(vec![0], table0.clone()), (vec![1], table1.clone())],
        )),
        _ => None,
    };
    let eliminated = match &built {
        Some(Ok(graph)) => Some((graph, var(graph, 0)?)),
        _ => None,
    };
    let mut report = Report::default();
    report.value(
        "indicator chain, the table of factor 0 of the eliminated graph, f0→v0 with the unit message",
        &table0,
        &[q(1, 1), q(1, 1)],
    );
    report.value(
        "indicator chain, the table of factor 1 of the eliminated graph, f1→v2 with the unit message",
        &table1,
        &[q(1, 1), q(1, 1)],
    );
    if let Some(built) = &built {
        report.built("the eliminated indicator chain", built);
    }
    if let Some((eliminated, variable)) = &eliminated {
        report.value(
            "eliminated indicator chain, variable 0",
            &brute_force_marginal(eliminated, *variable),
            &[q(2, 1), q(2, 1)],
        );
    }
    report.value(
        "indicator chain, variable 0",
        &brute_force_marginal(&g, v0),
        &[q(1, 1), q(1, 1)],
    );
    report.finish();
    Ok(())
}
