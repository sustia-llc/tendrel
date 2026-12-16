//! `FactorGraph::with_table` on a graph of two variables and two factors: a table of the length of the table of its factor, a shorter table, a longer table, and a factor that the graph does not have.

use tendrel_graph::{FactorGraph, FactorId, GraphError};

type Built = Result<FactorGraph<u8>, GraphError>;

/// The graph with the cardinalities `[2, 3]`, the factor `[0, 1]` with the table `1..=6`, and the factor `[1]` with the table `second`.
fn graph(second: Vec<u8>) -> Built {
    FactorGraph::new(
        vec![2, 3],
        vec![(vec![0, 1], vec![1, 2, 3, 4, 5, 6]), (vec![1], second)],
    )
}

/// The identifier of the factor at the position `index` of a graph of `index + 1` factors with empty scopes.
fn factor(index: usize) -> anyhow::Result<FactorId> {
    let wide: FactorGraph<u8> =
        FactorGraph::new(vec![], (0..=index).map(|_| (vec![], vec![0])).collect())?;
    wide.factors()
        .nth(index)
        .ok_or_else(|| anyhow::anyhow!("the fixture graph has no factor {index}"))
}

#[test]
fn with_table_replaces_one_table_and_checks_its_length() -> anyhow::Result<()> {
    let original = graph(vec![7, 8, 9])?;
    let rows: Vec<(&str, usize, Vec<u8>, Built)> = vec![
        (
            "factor 1 with a table of 3 entries",
            1,
            vec![10, 11, 12],
            graph(vec![10, 11, 12]),
        ),
        (
            "factor 1 with a table of 2 entries",
            1,
            vec![10, 11],
            Err(GraphError::TableLength {
                factor: 1,
                expected: 3,
                found: 2,
            }),
        ),
        (
            "factor 1 with a table of 4 entries",
            1,
            vec![10, 11, 12, 13],
            Err(GraphError::TableLength {
                factor: 1,
                expected: 3,
                found: 4,
            }),
        ),
        (
            "factor 2 with a table of 3 entries",
            2,
            vec![10, 11, 12],
            Err(GraphError::UnknownFactor { factor: 2 }),
        ),
    ];
    let mut mismatches: Vec<String> = Vec::new();
    for (what, index, table, expected) in rows {
        let observed = original.with_table(factor(index)?, table);
        if observed != expected {
            mismatches.push(format!(
                "{what}: observed {observed:?}, expected {expected:?}"
            ));
        }
    }
    assert!(
        mismatches.is_empty(),
        "{} mismatch(es):\n{}",
        mismatches.len(),
        mismatches.join("\n")
    );
    Ok(())
}
