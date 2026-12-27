//! The schedule by levels and the message identifiers: the hand levels of the chain, the star and T3; three graphs for which `levels` gives `NotATree`; two trees with no message; the order and the text of a message identifier; `inputs` and `belief_inputs` on the star; the accessors of a schedule from `from_levels`; and the text and the source of `ScheduleError::Graph`, built from a `GraphError::Allocation` with the list `"schedule"` and the error of a reservation of `usize::MAX` bytes, with the text of that source.

use std::error::Error;

use tendrel_graph::{FactorGraph, GraphError, MessageId, Schedule, ScheduleError, levels};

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

/// The message from the variable at the position `variable` of `graph` to the factor at the position `factor`.
fn vf<R>(graph: &FactorGraph<R>, variable: usize, factor: usize) -> anyhow::Result<MessageId> {
    let variable = graph
        .variables()
        .nth(variable)
        .ok_or_else(|| anyhow::anyhow!("fixture graph has no variable {variable}"))?;
    let factor = graph
        .factors()
        .nth(factor)
        .ok_or_else(|| anyhow::anyhow!("fixture graph has no factor {factor}"))?;
    Ok(MessageId::VariableToFactor { variable, factor })
}

/// The message from the factor at the position `factor` of `graph` to the variable at the position `variable`.
fn fv<R>(graph: &FactorGraph<R>, factor: usize, variable: usize) -> anyhow::Result<MessageId> {
    let factor = graph
        .factors()
        .nth(factor)
        .ok_or_else(|| anyhow::anyhow!("fixture graph has no factor {factor}"))?;
    let variable = graph
        .variables()
        .nth(variable)
        .ok_or_else(|| anyhow::anyhow!("fixture graph has no variable {variable}"))?;
    Ok(MessageId::FactorToVariable { factor, variable })
}

/// The text of `result`: the texts of the identifiers of each level, or the error.
fn show(result: &Result<Schedule, ScheduleError>) -> String {
    match result {
        Ok(schedule) => {
            let rows: Vec<String> = schedule
                .levels()
                .iter()
                .map(|level| {
                    let names: Vec<String> = level.iter().map(ToString::to_string).collect();
                    format!("[{}]", names.join(", "))
                })
                .collect();
            format!("Ok([{}])", rows.join(", "))
        }
        Err(error) => format!("Err({error:?})"),
    }
}

#[test]
fn levels_of_the_chain() -> anyhow::Result<()> {
    let g = graph(&[2, 2, 2], &[&[0, 1], &[1, 2]])?;
    let expected = Schedule::from_levels(vec![
        vec![vf(&g, 0, 0)?, vf(&g, 2, 1)?],
        vec![fv(&g, 0, 1)?, fv(&g, 1, 1)?],
        vec![vf(&g, 1, 0)?, vf(&g, 1, 1)?],
        vec![fv(&g, 0, 0)?, fv(&g, 1, 2)?],
    ]);
    let observed = levels(&g);
    let expected = Ok(expected);
    anyhow::ensure!(
        observed == expected,
        "chain: observed {}, expected {}",
        show(&observed),
        show(&expected)
    );
    Ok(())
}

#[test]
fn levels_of_the_star() -> anyhow::Result<()> {
    let g = graph(&[2, 2, 3, 2], &[&[1, 0], &[2, 1], &[1, 3]])?;
    let expected = Schedule::from_levels(vec![
        vec![vf(&g, 0, 0)?, vf(&g, 2, 1)?, vf(&g, 3, 2)?],
        vec![fv(&g, 0, 1)?, fv(&g, 1, 1)?, fv(&g, 2, 1)?],
        vec![vf(&g, 1, 0)?, vf(&g, 1, 1)?, vf(&g, 1, 2)?],
        vec![fv(&g, 0, 0)?, fv(&g, 1, 2)?, fv(&g, 2, 3)?],
    ]);
    let observed = levels(&g);
    let expected = Ok(expected);
    anyhow::ensure!(
        observed == expected,
        "star: observed {}, expected {}",
        show(&observed),
        show(&expected)
    );
    Ok(())
}

#[test]
fn levels_of_t3() -> anyhow::Result<()> {
    let g = graph(&[2, 3, 2, 2], &[&[2, 0, 1], &[3, 1], &[0]])?;
    let expected = Schedule::from_levels(vec![
        vec![vf(&g, 2, 0)?, vf(&g, 3, 1)?, fv(&g, 2, 0)?],
        vec![vf(&g, 0, 0)?, fv(&g, 1, 1)?],
        vec![vf(&g, 1, 0)?, fv(&g, 0, 1)?],
        vec![vf(&g, 1, 1)?, fv(&g, 0, 0)?, fv(&g, 0, 2)?],
        vec![vf(&g, 0, 2)?, fv(&g, 1, 3)?],
    ]);
    let observed = levels(&g);
    let expected = Ok(expected);
    anyhow::ensure!(
        observed == expected,
        "T3: observed {}, expected {}",
        show(&observed),
        show(&expected)
    );
    Ok(())
}

#[test]
fn levels_of_a_graph_that_is_not_a_tree() -> anyhow::Result<()> {
    let cases = [
        (
            "triangle K",
            graph(&[2, 2, 2], &[&[0, 1], &[1, 2], &[2, 0]])?,
        ),
        ("apart with weights", graph(&[2, 2], &[&[0], &[1]])?),
        ("no variable and no factor", graph(&[], &[])?),
    ];
    for (name, g) in &cases {
        anyhow::ensure!(
            !g.is_tree()?,
            "fixture {name}: observed is_tree() true, expected false"
        );
        let observed = levels(g);
        anyhow::ensure!(
            observed == Err(ScheduleError::NotATree),
            "{name}: observed {observed:?}, expected Err(NotATree)"
        );
    }
    Ok(())
}

#[test]
fn levels_of_a_tree_with_no_message() -> anyhow::Result<()> {
    let cases = [
        ("one variable with no factor", graph(&[2], &[])?),
        (
            "one factor with an empty scope and no variable",
            graph(&[], &[&[]])?,
        ),
    ];
    for (name, g) in &cases {
        let observed = levels(g).map(|schedule| schedule.levels().to_vec());
        anyhow::ensure!(
            observed == Ok(vec![]),
            "{name}: observed {observed:?}, expected Ok of 0 levels"
        );
    }
    Ok(())
}

#[test]
fn accessors_of_a_schedule() -> anyhow::Result<()> {
    let g = graph(&[2, 2, 2], &[&[0, 1], &[1, 2]])?;
    let given = vec![
        vec![fv(&g, 1, 2)?, vf(&g, 0, 0)?, fv(&g, 1, 2)?],
        vec![],
        vec![vf(&g, 1, 1)?],
    ];
    let schedule = Schedule::from_levels(given.clone());
    anyhow::ensure!(
        schedule.levels() == given.as_slice(),
        "levels() of from_levels: observed {:?}, expected {given:?}",
        schedule.levels()
    );
    anyhow::ensure!(
        schedule.message_count() == 4,
        "message_count() of levels of 3, 0 and 1 messages: observed {}, expected 4",
        schedule.message_count()
    );
    let empty = Schedule::from_levels(vec![]);
    anyhow::ensure!(
        empty.message_count() == 0,
        "message_count() of 0 levels: observed {}, expected 0",
        empty.message_count()
    );
    Ok(())
}

#[test]
fn graph_error_of_a_schedule_text_and_source() -> anyhow::Result<()> {
    let source = match Vec::<u8>::new().try_reserve_exact(usize::MAX) {
        Err(source) => source,
        Ok(()) => anyhow::bail!("the reservation of usize::MAX bytes succeeded"),
    };
    let inner = GraphError::Allocation {
        list: "schedule",
        count: 7,
        source,
    };
    let error = ScheduleError::from(inner.clone());
    anyhow::ensure!(
        error == ScheduleError::Graph(inner.clone()),
        "ScheduleError::from of Allocation with the list \"schedule\" and the count 7: observed {error:?}, expected Graph({inner:?})"
    );
    let text = error.to_string();
    let expected = "the index of the graph or a list of the schedule was not built";
    anyhow::ensure!(
        text == expected,
        "text of Graph: observed {text:?}, expected {expected:?}"
    );
    let observed = error
        .source()
        .and_then(|source| source.downcast_ref::<GraphError>());
    anyhow::ensure!(
        observed == Some(&inner),
        "source() of Graph: observed {observed:?}, expected Some({inner:?})"
    );
    let text = observed.map(ToString::to_string);
    let expected = "no memory for the schedule list of 7 entries";
    anyhow::ensure!(
        text.as_deref() == Some(expected),
        "text of source() of Graph: observed {text:?}, expected Some({expected:?})"
    );
    Ok(())
}

#[test]
fn order_and_text_of_a_message() -> anyhow::Result<()> {
    let g = graph(&[2, 2, 3, 2], &[&[1, 0], &[2, 1], &[1, 3]])?;
    let mut sorted = [
        fv(&g, 1, 2)?,
        fv(&g, 1, 1)?,
        fv(&g, 0, 1)?,
        vf(&g, 1, 2)?,
        vf(&g, 1, 0)?,
        vf(&g, 0, 0)?,
    ];
    sorted.sort();
    let observed: Vec<String> = sorted.iter().map(ToString::to_string).collect();
    let expected = ["v0→f0", "v1→f0", "v1→f2", "f0→v1", "f1→v1", "f1→v2"];
    anyhow::ensure!(
        observed == expected,
        "sorted identifiers: observed {observed:?}, expected {expected:?}"
    );
    Ok(())
}

#[test]
fn inputs_of_a_message() -> anyhow::Result<()> {
    let g = graph(&[2, 2, 3, 2], &[&[1, 0], &[2, 1], &[1, 3]])?;
    let ternary = graph(&[2, 3, 2], &[&[2, 0, 1]])?;
    let other = graph(&[2, 2, 2, 2, 2], &[&[0, 1], &[1, 2], &[2, 3], &[3, 4]])?;
    let cases = [
        (
            "star, v1→f0",
            g.inputs(vf(&g, 1, 0)?)?,
            Some(vec![fv(&g, 1, 1)?, fv(&g, 2, 1)?]),
        ),
        (
            "star, v1→f1",
            g.inputs(vf(&g, 1, 1)?)?,
            Some(vec![fv(&g, 0, 1)?, fv(&g, 2, 1)?]),
        ),
        ("star, v0→f0", g.inputs(vf(&g, 0, 0)?)?, Some(vec![])),
        (
            "star, f1→v1",
            g.inputs(fv(&g, 1, 1)?)?,
            Some(vec![vf(&g, 2, 1)?]),
        ),
        (
            "ternary on [2, 0, 1], f0→v0",
            ternary.inputs(fv(&ternary, 0, 0)?)?,
            Some(vec![vf(&ternary, 2, 0)?, vf(&ternary, 1, 0)?]),
        ),
        (
            "star, v0→f1, where the scope of factor 1 does not hold variable 0",
            g.inputs(vf(&g, 0, 1)?)?,
            None,
        ),
        (
            "star, f1→v0, where the scope of factor 1 does not hold variable 0",
            g.inputs(fv(&g, 1, 0)?)?,
            None,
        ),
        (
            "star, v4→f0, where the star has no variable 4",
            g.inputs(vf(&other, 4, 0)?)?,
            None,
        ),
        (
            "star, f0→v4, where the star has no variable 4",
            g.inputs(fv(&other, 0, 4)?)?,
            None,
        ),
        (
            "star, v1→f3, where the star has no factor 3",
            g.inputs(vf(&other, 1, 3)?)?,
            None,
        ),
        (
            "star, f3→v1, where the star has no factor 3",
            g.inputs(fv(&other, 3, 1)?)?,
            None,
        ),
    ];
    for (name, observed, expected) in &cases {
        anyhow::ensure!(
            observed == expected,
            "inputs of {name}: observed {observed:?}, expected {expected:?}"
        );
    }
    Ok(())
}

#[test]
fn belief_inputs_of_a_variable() -> anyhow::Result<()> {
    let g = graph(&[2, 2, 3, 2], &[&[1, 0], &[2, 1], &[1, 3]])?;
    let lone = graph(&[2], &[])?;
    let other = graph(&[2, 2, 2, 2, 2], &[&[0, 1], &[1, 2], &[2, 3], &[3, 4]])?;
    let variable = |graph: &FactorGraph<u8>, index: usize| {
        graph
            .variables()
            .nth(index)
            .ok_or_else(|| anyhow::anyhow!("fixture graph has no variable {index}"))
    };
    let cases = [
        (
            "star, variable 1",
            g.belief_inputs(variable(&g, 1)?)?,
            Some(vec![fv(&g, 0, 1)?, fv(&g, 1, 1)?, fv(&g, 2, 1)?]),
        ),
        (
            "star, variable 3",
            g.belief_inputs(variable(&g, 3)?)?,
            Some(vec![fv(&g, 2, 3)?]),
        ),
        (
            "one variable with no factor, variable 0",
            lone.belief_inputs(variable(&lone, 0)?)?,
            Some(vec![]),
        ),
        (
            "star, variable 4, where the star has no variable 4",
            g.belief_inputs(variable(&other, 4)?)?,
            None,
        ),
    ];
    for (name, observed, expected) in &cases {
        anyhow::ensure!(
            observed == expected,
            "belief_inputs of {name}: observed {observed:?}, expected {expected:?}"
        );
    }
    Ok(())
}
