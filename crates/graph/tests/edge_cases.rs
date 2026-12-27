//! The tree test, the constructor, `entry` and the accessors on the fixtures of this file: a graph with no factor, a variable in no scope, a factor with an empty scope, a variable with the cardinality 0, a scope that is not ascending, and a chain.

use tendrel_graph::{FactorGraph, FactorId, GraphError, VarId};

type Built = Result<FactorGraph<u8>, GraphError>;

fn tree(cardinalities: Vec<usize>, factors: Vec<(Vec<usize>, Vec<u8>)>) -> anyhow::Result<bool> {
    Ok(FactorGraph::new(cardinalities, factors)?.is_tree()?)
}

fn factor<R>(graph: &FactorGraph<R>, index: usize) -> anyhow::Result<FactorId> {
    graph
        .factors()
        .nth(index)
        .ok_or_else(|| anyhow::anyhow!("fixture graph has no factor {index}"))
}

#[test]
fn edge_graph_with_no_factor() -> anyhow::Result<()> {
    let one = tree(vec![2], vec![])?;
    assert!(
        one,
        "one variable, no factor: observed is_tree = {one}, expected true"
    );
    let two = tree(vec![2, 2], vec![])?;
    assert!(
        !two,
        "two variables, no factor: observed is_tree = {two}, expected false"
    );
    Ok(())
}

#[test]
fn edge_variable_in_no_scope() -> anyhow::Result<()> {
    let observed = tree(vec![2, 2, 2], vec![(vec![0, 1], vec![1; 4])])?;
    assert!(
        !observed,
        "variable 2 in no scope: observed is_tree = {observed}, expected false"
    );
    Ok(())
}

#[test]
fn edge_factor_with_empty_scope() -> anyhow::Result<()> {
    let alone = tree(vec![], vec![(vec![], vec![1])])?;
    assert!(
        alone,
        "one empty-scope factor: observed is_tree = {alone}, expected true"
    );
    let beside = tree(vec![2], vec![(vec![], vec![1]), (vec![0], vec![1; 2])])?;
    assert!(
        !beside,
        "empty-scope factor beside a tree: observed is_tree = {beside}, expected false"
    );
    let short: Built = FactorGraph::new(vec![], vec![(vec![], vec![])]);
    let expected = GraphError::TableLength {
        factor: 0,
        expected: 1,
        found: 0,
    };
    assert!(
        short.as_ref().err() == Some(&expected),
        "empty scope, empty table: observed {short:?}, expected Err({expected:?})"
    );
    Ok(())
}

#[test]
fn edge_zero_cardinality_variable() -> anyhow::Result<()> {
    let observed = tree(vec![0, 2], vec![(vec![0, 1], vec![])])?;
    assert!(
        observed,
        "cardinalities [0, 2], one factor: observed is_tree = {observed}, expected true"
    );
    Ok(())
}

#[test]
fn table_size_is_zero_with_a_zero_cardinality() {
    let late_zero: Built = FactorGraph::new(vec![usize::MAX, 2, 0], vec![(vec![0, 1, 2], vec![])]);
    assert!(
        late_zero.is_ok(),
        "scope [0, 1, 2]: observed {late_zero:?}, expected Ok"
    );
    let early_zero: Built = FactorGraph::new(vec![usize::MAX, 2, 0], vec![(vec![2, 0, 1], vec![])]);
    assert!(
        early_zero.is_ok(),
        "scope [2, 0, 1]: observed {early_zero:?}, expected Ok"
    );
    let no_zero: Built = FactorGraph::new(vec![usize::MAX, 2], vec![(vec![0, 1], vec![])]);
    assert!(
        no_zero.as_ref().err() == Some(&GraphError::TableSizeOverflow { factor: 0 }),
        "cardinalities [usize::MAX, 2]: observed {no_zero:?}, expected TableSizeOverflow"
    );
}

#[test]
fn edge_entry_is_row_major_and_checked() -> anyhow::Result<()> {
    let two_factors = FactorGraph::new(vec![], vec![(vec![], vec![0u8]), (vec![], vec![0u8])])?;
    let unknown = factor(&two_factors, 1)?;

    let graph = FactorGraph::new(vec![2, 3], vec![(vec![0, 1], vec![0u8, 1, 2, 3, 4, 5])])?;
    let known = factor(&graph, 0)?;
    let observed = [
        graph.entry(known, &[1, 0]).copied(),
        graph.entry(known, &[0, 2]).copied(),
        graph.entry(known, &[1, 2]).copied(),
        graph.entry(known, &[2, 0]).copied(),
        graph.entry(known, &[1]).copied(),
        graph.entry(unknown, &[0, 0]).copied(),
        graph.entry(known, &[0, 3]).copied(),
    ];
    let expected = [Some(3), Some(2), Some(5), None, None, None, None];
    assert!(
        observed == expected,
        "cardinalities [2, 3]: observed {observed:?}, expected {expected:?}"
    );

    let wider = FactorGraph::new(vec![2, 3, 2], vec![(vec![0, 1], vec![0u8, 1, 2, 3, 4, 5])])?;
    let known = factor(&wider, 0)?;
    let observed = [
        wider.entry(known, &[1, 0, 1]).copied(),
        wider.entry(known, &[1, 0]).copied(),
        wider.entry(known, &[1, 0, 2]).copied(),
        wider.entry(known, &[1, 0, 1, 9]).copied(),
    ];
    let expected = [Some(3), None, None, None];
    assert!(
        observed == expected,
        "cardinalities [2, 3, 2]: observed {observed:?}, expected {expected:?}"
    );
    Ok(())
}

#[test]
fn edge_entry_follows_the_scope_order() -> anyhow::Result<()> {
    let graph = FactorGraph::new(vec![2, 3], vec![(vec![1, 0], vec![0u8, 1, 2, 3, 4, 5])])?;
    let known = factor(&graph, 0)?;
    let observed = [
        graph.entry(known, &[0, 0]).copied(),
        graph.entry(known, &[1, 0]).copied(),
        graph.entry(known, &[0, 1]).copied(),
        graph.entry(known, &[1, 1]).copied(),
        graph.entry(known, &[0, 2]).copied(),
        graph.entry(known, &[1, 2]).copied(),
    ];
    let expected = [Some(0), Some(1), Some(2), Some(3), Some(4), Some(5)];
    assert!(
        observed == expected,
        "scope [1, 0]: observed {observed:?}, expected {expected:?}"
    );
    Ok(())
}

#[test]
fn edge_table_length_with_a_zero_cardinality() {
    let observed: Built = FactorGraph::new(vec![0, 2], vec![(vec![0, 1], vec![1u8])]);
    let expected = GraphError::TableLength {
        factor: 0,
        expected: 0,
        found: 1,
    };
    assert!(
        observed.as_ref().err() == Some(&expected),
        "cardinalities [0, 2], table of 1 entry: observed {observed:?}, expected Err({expected:?})"
    );
}

#[test]
fn edge_accessors_on_the_chain() -> anyhow::Result<()> {
    let graph = FactorGraph::new(
        vec![2, 3, 4],
        vec![
            (vec![0, 1], vec![1u8, 2, 3, 4, 5, 6]),
            (
                vec![1, 2],
                vec![7u8, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18],
            ),
        ],
    )?;

    let cardinalities = graph.cardinalities();
    assert!(
        cardinalities == [2, 3, 4],
        "cardinalities: observed {cardinalities:?}, expected [2, 3, 4]"
    );
    let factor_count = graph.factor_count();
    assert!(
        factor_count == 2,
        "factor_count: observed {factor_count}, expected 2"
    );
    let variables: Vec<usize> = graph.variables().map(VarId::index).collect();
    assert!(
        variables == [0, 1, 2],
        "variables: observed {variables:?}, expected [0, 1, 2]"
    );
    let factors: Vec<usize> = graph.factors().map(FactorId::index).collect();
    assert!(
        factors == [0, 1],
        "factors: observed {factors:?}, expected [0, 1]"
    );

    let first = factor(&graph, 0)?;
    let second = factor(&graph, 1)?;
    let scopes = [graph.scope(first), graph.scope(second)];
    let expected: [Option<&[usize]>; 2] = [Some(&[0, 1]), Some(&[1, 2])];
    assert!(
        scopes == expected,
        "scopes: observed {scopes:?}, expected {expected:?}"
    );
    let tables = [graph.table(first), graph.table(second)];
    let expected: [Option<&[u8]>; 2] = [
        Some(&[1, 2, 3, 4, 5, 6]),
        Some(&[7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]),
    ];
    assert!(
        tables == expected,
        "tables: observed {tables:?}, expected {expected:?}"
    );

    let three_factors = FactorGraph::new(
        vec![],
        vec![
            (vec![], vec![0u8]),
            (vec![], vec![0u8]),
            (vec![], vec![0u8]),
        ],
    )?;
    let unknown = factor(&three_factors, 2)?;
    let scope = graph.scope(unknown);
    assert!(
        scope.is_none(),
        "scope of a factor with index 2: observed {scope:?}, expected None"
    );
    let table = graph.table(unknown);
    assert!(
        table.is_none(),
        "table of a factor with index 2: observed {table:?}, expected None"
    );
    Ok(())
}

/// Three variables with the cardinalities `[2, 3, 4]`, and three factors with the scopes `[0, 1]`, `[2, 1]` and `[]`.
fn three_scopes() -> anyhow::Result<FactorGraph<u8>> {
    Ok(FactorGraph::new(
        vec![2, 3, 4],
        vec![
            (vec![0, 1], vec![1u8, 2, 3, 4, 5, 6]),
            (
                vec![2, 1],
                vec![7u8, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18],
            ),
            (vec![], vec![19u8]),
        ],
    )?)
}

#[test]
fn factor_accessor_gives_scope_and_table() -> anyhow::Result<()> {
    let graph = three_scopes()?;
    let four_factors = FactorGraph::new(vec![], (0..4).map(|_| (vec![], vec![0u8])).collect())?;
    let unknown = factor(&four_factors, 3)?;
    let observed = [
        graph.factor(factor(&graph, 0)?),
        graph.factor(factor(&graph, 1)?),
        graph.factor(factor(&graph, 2)?),
        graph.factor(unknown),
    ];
    let expected: [Option<(&[usize], &[u8])>; 4] = [
        Some((&[0, 1], &[1, 2, 3, 4, 5, 6])),
        Some((&[2, 1], &[7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18])),
        Some((&[], &[19])),
        None,
    ];
    assert!(
        observed == expected,
        "factor at the positions 0, 1, 2 and 3: observed {observed:?}, expected {expected:?}"
    );
    Ok(())
}

#[test]
fn scopes_accessor_gives_each_factor_in_order() -> anyhow::Result<()> {
    let graph = three_scopes()?;
    let observed: Vec<(usize, &[usize])> = graph
        .scopes()
        .map(|(id, scope)| (id.index(), scope))
        .collect();
    let expected: [(usize, &[usize]); 3] = [(0, &[0, 1]), (1, &[2, 1]), (2, &[])];
    assert!(
        observed == expected,
        "three factors: observed {observed:?}, expected {expected:?}"
    );

    let empty: FactorGraph<u8> = FactorGraph::new(vec![2, 2], vec![])?;
    let observed: Vec<(usize, &[usize])> = empty
        .scopes()
        .map(|(id, scope)| (id.index(), scope))
        .collect();
    assert!(
        observed.is_empty(),
        "no factor: observed {observed:?}, expected []"
    );
    Ok(())
}
