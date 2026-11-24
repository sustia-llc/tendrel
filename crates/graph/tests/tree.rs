//! The tree test on the incidence graph: the pair, the chain, the graph with no node, a cycle, and a graph whose edge count fits and that is not connected.

use tendrel_graph::FactorGraph;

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
    let pair = graph(vec![2, 3], &[&[0, 1]])?.is_tree();
    assert!(pair, "pair: observed is_tree = {pair}, expected true");
    let chain = graph(vec![2, 2, 2], &[&[0, 1], &[1, 2]])?.is_tree();
    assert!(chain, "chain: observed is_tree = {chain}, expected true");
    let empty = graph(vec![], &[])?.is_tree();
    assert!(
        !empty,
        "graph with no node: observed is_tree = {empty}, expected false"
    );
    Ok(())
}

#[test]
fn f_cycle_is_not_a_tree() -> anyhow::Result<()> {
    let observed = graph(vec![2, 2, 2], &[&[0, 1], &[1, 2], &[0, 2]])?.is_tree();
    assert!(
        !observed,
        "F-cycle: observed is_tree = {observed}, expected false"
    );
    Ok(())
}

#[test]
fn f_count_is_not_a_tree() -> anyhow::Result<()> {
    let observed = graph(vec![2, 2, 2], &[&[0, 1], &[0, 1]])?.is_tree();
    assert!(
        !observed,
        "F-count: observed is_tree = {observed}, expected false"
    );
    Ok(())
}
