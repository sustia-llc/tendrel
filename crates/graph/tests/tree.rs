//! The tree test on the incidence graph: the pair, the chain, the graph with no node, a cycle, and a graph whose edge count fits and that is not connected. Also the text and the source of `GraphError::Allocation`, built with the list `"tree test"` from the error of a reservation of `usize::MAX` bytes.

use std::collections::TryReserveError;
use std::error::Error;

use tendrel_graph::{FactorGraph, GraphError};

fn graph(cardinalities: Vec<usize>, scopes: &[&[usize]]) -> anyhow::Result<FactorGraph<u8>> {
    let mut factors = Vec::new();
    for scope in scopes {
        let mut size = 1usize;
        for &variable in *scope {
            let cardinality = cardinalities
                .get(variable)
                .ok_or_else(|| anyhow::anyhow!("fixture scope names variable {variable}"))?;
            size *= cardinality;
        }
        factors.push((scope.to_vec(), vec![1u8; size]));
    }
    Ok(FactorGraph::new(cardinalities, factors)?)
}

#[test]
fn tree_test_values() -> anyhow::Result<()> {
    let pair = graph(vec![2, 3], &[&[0, 1]])?.is_tree()?;
    assert!(pair, "pair: observed is_tree = {pair}, expected true");
    let chain = graph(vec![2, 2, 2], &[&[0, 1], &[1, 2]])?.is_tree()?;
    assert!(chain, "chain: observed is_tree = {chain}, expected true");
    let empty = graph(vec![], &[])?.is_tree()?;
    assert!(
        !empty,
        "graph with no node: observed is_tree = {empty}, expected false"
    );
    Ok(())
}

#[test]
fn f_cycle_is_not_a_tree() -> anyhow::Result<()> {
    let observed = graph(vec![2, 2, 2], &[&[0, 1], &[1, 2], &[0, 2]])?.is_tree()?;
    assert!(
        !observed,
        "F-cycle: observed is_tree = {observed}, expected false"
    );
    Ok(())
}

#[test]
fn f_count_is_not_a_tree() -> anyhow::Result<()> {
    let observed = graph(vec![2, 2, 2], &[&[0, 1], &[0, 1]])?.is_tree()?;
    assert!(
        !observed,
        "F-count: observed is_tree = {observed}, expected false"
    );
    Ok(())
}

#[test]
fn allocation_error_text_and_source() -> anyhow::Result<()> {
    let source = match Vec::<u8>::new().try_reserve_exact(usize::MAX) {
        Err(source) => source,
        Ok(()) => anyhow::bail!("the reservation of usize::MAX bytes succeeded"),
    };
    let error = GraphError::Allocation {
        list: "tree test",
        count: 7,
        source: source.clone(),
    };
    let text = error.to_string();
    let expected = "no memory for the tree test list of 7 entries";
    anyhow::ensure!(
        text == expected,
        "text of Allocation with the list \"tree test\" and the count 7: observed {text:?}, expected {expected:?}"
    );
    let observed = error
        .source()
        .and_then(|inner| inner.downcast_ref::<TryReserveError>());
    anyhow::ensure!(
        observed == Some(&source),
        "source() of Allocation with the list \"tree test\" and the count 7: observed {observed:?}, expected Some({source:?})"
    );
    Ok(())
}
