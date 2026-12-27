//! The index `Incidence` of a graph, each method on the index of the graph that built it: `factors_of` on the star, T3 and one variable with no factor; `is_tree` on three trees and four graphs that are not trees, where one of the four has an edge count of its node count minus 1; `inputs` on the star and a ternary factor; and `belief_inputs` on the star and one variable with no factor.

use tendrel_graph::{FactorGraph, FactorId, MessageId, VarId};

/// A graph with the cardinalities `cardinalities` and one factor for each scope of `scopes`, with a table of the entry 1.
fn graph(cardinalities: &[usize], scopes: &[&[usize]]) -> anyhow::Result<FactorGraph<u8>> {
    let mut factors = Vec::new();
    for scope in scopes {
        let mut size = 1usize;
        for &variable in *scope {
            size *= cardinalities
                .get(variable)
                .ok_or_else(|| anyhow::anyhow!("fixture scope names the variable {variable}"))?;
        }
        factors.push((scope.to_vec(), vec![1u8; size]));
    }
    Ok(FactorGraph::new(cardinalities.to_vec(), factors)?)
}

/// The identifier of the variable at the position `index` of `graph`.
fn var<R>(graph: &FactorGraph<R>, index: usize) -> anyhow::Result<VarId> {
    graph
        .variables()
        .nth(index)
        .ok_or_else(|| anyhow::anyhow!("fixture graph has no variable {index}"))
}

/// The identifier of the factor at the position `index` of `graph`.
fn fac<R>(graph: &FactorGraph<R>, index: usize) -> anyhow::Result<FactorId> {
    graph
        .factors()
        .nth(index)
        .ok_or_else(|| anyhow::anyhow!("fixture graph has no factor {index}"))
}

/// The message from the variable at the position `variable` of `graph` to the factor at the position `factor`.
fn vf<R>(graph: &FactorGraph<R>, variable: usize, factor: usize) -> anyhow::Result<MessageId> {
    Ok(MessageId::VariableToFactor {
        variable: var(graph, variable)?,
        factor: fac(graph, factor)?,
    })
}

/// The message from the factor at the position `factor` of `graph` to the variable at the position `variable`.
fn fv<R>(graph: &FactorGraph<R>, factor: usize, variable: usize) -> anyhow::Result<MessageId> {
    Ok(MessageId::FactorToVariable {
        factor: fac(graph, factor)?,
        variable: var(graph, variable)?,
    })
}

/// The star, with scopes `[1, 0]`, `[2, 1]` and `[1, 3]`.
fn star() -> anyhow::Result<FactorGraph<u8>> {
    graph(&[2, 2, 3, 2], &[&[1, 0], &[2, 1], &[1, 3]])
}

/// A chain of five variables, which gives the variable identifier 4 and the factor identifier 3.
fn other() -> anyhow::Result<FactorGraph<u8>> {
    graph(&[2, 2, 2, 2, 2], &[&[0, 1], &[1, 2], &[2, 3], &[3, 4]])
}

#[test]
fn factors_of_a_variable() -> anyhow::Result<()> {
    let g = star()?;
    let t3 = graph(&[2, 3, 2, 2], &[&[2, 0, 1], &[3, 1], &[0]])?;
    let lone = graph(&[2], &[])?;
    let other = other()?;
    let (gi, t3i, lonei) = (g.incidence()?, t3.incidence()?, lone.incidence()?);
    let cases = [
        (
            "star, variable 0",
            gi.factors_of(var(&g, 0)?),
            Some(vec![fac(&g, 0)?]),
        ),
        (
            "star, variable 1",
            gi.factors_of(var(&g, 1)?),
            Some(vec![fac(&g, 0)?, fac(&g, 1)?, fac(&g, 2)?]),
        ),
        (
            "star, variable 3",
            gi.factors_of(var(&g, 3)?),
            Some(vec![fac(&g, 2)?]),
        ),
        (
            "T3, variable 0",
            t3i.factors_of(var(&t3, 0)?),
            Some(vec![fac(&t3, 0)?, fac(&t3, 2)?]),
        ),
        (
            "T3, variable 1",
            t3i.factors_of(var(&t3, 1)?),
            Some(vec![fac(&t3, 0)?, fac(&t3, 1)?]),
        ),
        (
            "one variable with no factor, variable 0",
            lonei.factors_of(var(&lone, 0)?),
            Some(vec![]),
        ),
        (
            "star, variable 4, where the star has no variable 4",
            gi.factors_of(var(&other, 4)?),
            None,
        ),
    ];
    for (name, observed, expected) in &cases {
        let observed = observed.map(<[FactorId]>::to_vec);
        anyhow::ensure!(
            &observed == expected,
            "factors_of of {name}: observed {observed:?}, expected {expected:?}"
        );
    }
    Ok(())
}

#[test]
fn tree_test_of_an_index() -> anyhow::Result<()> {
    let cases = [
        ("star", star()?, true),
        ("one variable with no factor", graph(&[2], &[])?, true),
        (
            "one factor with an empty scope and no variable",
            graph(&[], &[&[]])?,
            true,
        ),
        (
            "triangle K",
            graph(&[2, 2, 2], &[&[0, 1], &[1, 2], &[2, 0]])?,
            false,
        ),
        ("two variables apart", graph(&[2, 2], &[&[0], &[1]])?, false),
        (
            "a triangle of three factors on three variables and a fourth variable in no scope, with 7 nodes and 6 edges",
            graph(&[2, 2, 2, 2], &[&[0, 1], &[1, 2], &[2, 0]])?,
            false,
        ),
        ("no variable and no factor", graph(&[], &[])?, false),
    ];
    for (name, g, expected) in &cases {
        let observed = g.incidence()?.is_tree();
        anyhow::ensure!(
            observed == *expected,
            "is_tree of the index of {name}: observed {observed}, expected {expected}"
        );
    }
    Ok(())
}

#[test]
fn inputs_of_a_message_from_an_index() -> anyhow::Result<()> {
    let g = star()?;
    let ternary = graph(&[2, 3, 2], &[&[2, 0, 1]])?;
    let other = other()?;
    let (gi, ti) = (g.incidence()?, ternary.incidence()?);
    let cases = [
        (
            "star, v1→f0",
            gi.inputs(&g, vf(&g, 1, 0)?),
            Some(vec![fv(&g, 1, 1)?, fv(&g, 2, 1)?]),
        ),
        (
            "star, v1→f1",
            gi.inputs(&g, vf(&g, 1, 1)?),
            Some(vec![fv(&g, 0, 1)?, fv(&g, 2, 1)?]),
        ),
        (
            "star, v1→f2",
            gi.inputs(&g, vf(&g, 1, 2)?),
            Some(vec![fv(&g, 0, 1)?, fv(&g, 1, 1)?]),
        ),
        ("star, v0→f0", gi.inputs(&g, vf(&g, 0, 0)?), Some(vec![])),
        (
            "star, f1→v1",
            gi.inputs(&g, fv(&g, 1, 1)?),
            Some(vec![vf(&g, 2, 1)?]),
        ),
        (
            "ternary on [2, 0, 1], f0→v0",
            ti.inputs(&ternary, fv(&ternary, 0, 0)?),
            Some(vec![vf(&ternary, 2, 0)?, vf(&ternary, 1, 0)?]),
        ),
        (
            "star, v0→f1, where the scope of factor 1 does not hold variable 0",
            gi.inputs(&g, vf(&g, 0, 1)?),
            None,
        ),
        (
            "star, f1→v0, where the scope of factor 1 does not hold variable 0",
            gi.inputs(&g, fv(&g, 1, 0)?),
            None,
        ),
        (
            "star, v4→f0, where the star has no variable 4",
            gi.inputs(&g, vf(&other, 4, 0)?),
            None,
        ),
        (
            "star, f0→v4, where the star has no variable 4",
            gi.inputs(&g, fv(&other, 0, 4)?),
            None,
        ),
        (
            "star, v1→f3, where the star has no factor 3",
            gi.inputs(&g, vf(&other, 1, 3)?),
            None,
        ),
        (
            "star, f3→v1, where the star has no factor 3",
            gi.inputs(&g, fv(&other, 3, 1)?),
            None,
        ),
    ];
    for (name, observed, expected) in &cases {
        anyhow::ensure!(
            observed == expected,
            "Incidence::inputs of {name}: observed {observed:?}, expected {expected:?}"
        );
    }
    Ok(())
}

#[test]
fn belief_inputs_of_a_variable_from_an_index() -> anyhow::Result<()> {
    let g = star()?;
    let lone = graph(&[2], &[])?;
    let other = other()?;
    let (gi, lonei) = (g.incidence()?, lone.incidence()?);
    let cases = [
        (
            "star, variable 1",
            gi.belief_inputs(var(&g, 1)?),
            Some(vec![fv(&g, 0, 1)?, fv(&g, 1, 1)?, fv(&g, 2, 1)?]),
        ),
        (
            "star, variable 3",
            gi.belief_inputs(var(&g, 3)?),
            Some(vec![fv(&g, 2, 3)?]),
        ),
        (
            "one variable with no factor, variable 0",
            lonei.belief_inputs(var(&lone, 0)?),
            Some(vec![]),
        ),
        (
            "star, variable 4, where the star has no variable 4",
            gi.belief_inputs(var(&other, 4)?),
            None,
        ),
    ];
    for (name, observed, expected) in &cases {
        anyhow::ensure!(
            observed == expected,
            "Incidence::belief_inputs of {name}: observed {observed:?}, expected {expected:?}"
        );
    }
    Ok(())
}
