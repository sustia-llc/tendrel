//! `HmmModel::new` on tables of each wrong length and of a size that overflows, with the order of its checks, on counts of 0 and on entries that are negative; the getters of a model; the text of each variant of `HmmError`; and `HmmModel::to_graph` on an empty list, on a symbol that is not below the symbol count, on three symbols of a model of two states and two symbols, on one symbol, and on models whose state count is not their symbol count.

use tendrel_graph::{FactorGraph, HmmError, HmmModel};

/// The cardinalities of a graph, and the scope and the table of each factor in the order of the factor positions.
type Parts<P> = (Vec<usize>, Vec<(Vec<usize>, Vec<P>)>);

/// The parts of `graph`, read with `cardinalities`, `factors` and `factor`.
fn parts<P: Clone>(graph: &FactorGraph<P>) -> anyhow::Result<Parts<P>> {
    let mut factors = Vec::with_capacity(graph.factor_count());
    for id in graph.factors() {
        let (scope, table) = graph
            .factor(id)
            .ok_or_else(|| anyhow::anyhow!("the graph has no factor {}", id.index()))?;
        factors.push((scope.to_vec(), table.to_vec()));
    }
    Ok((graph.cardinalities().to_vec(), factors))
}

/// Whether a call returned `Ok`, or its error.
type Checked = Result<(), HmmError>;

/// Panics with the count and the text of each mismatch when `mismatches` is not empty.
fn finish(mismatches: &[String]) {
    assert!(
        mismatches.is_empty(),
        "{} mismatch(es):\n{}",
        mismatches.len(),
        mismatches.join("\n")
    );
}

#[test]
fn new_checks_the_lengths_in_order() {
    let length = |table, expected, found| HmmError::TableLength {
        table,
        expected,
        found,
    };
    let rows: Vec<(&str, [usize; 5], Checked)> = vec![
        (
            "a start of 1 entry, with a transition of 6 and an emission of 4",
            [2, 3, 1, 6, 4],
            Err(length("start", 2, 1)),
        ),
        (
            "a start of 3 entries",
            [2, 3, 3, 4, 6],
            Err(length("start", 2, 3)),
        ),
        (
            "a transition of states * symbols = 6 entries",
            [2, 3, 2, 6, 6],
            Err(length("transition", 4, 6)),
        ),
        (
            "a transition of 3 entries, with an emission of 4",
            [2, 3, 2, 3, 4],
            Err(length("transition", 4, 3)),
        ),
        (
            "an emission of states * states = 4 entries",
            [2, 3, 2, 4, 4],
            Err(length("emission", 6, 4)),
        ),
        (
            "an emission of 7 entries",
            [2, 3, 2, 4, 7],
            Err(length("emission", 6, 7)),
        ),
        ("each table of its size", [2, 3, 2, 4, 6], Ok(())),
        (
            "usize::MAX symbols",
            [2, usize::MAX, 2, 4, 0],
            Err(HmmError::TableSizeOverflow { table: "emission" }),
        ),
        ("0 states and 0 symbols", [0, 0, 0, 0, 0], Ok(())),
        ("0 states and 5 symbols", [0, 5, 0, 0, 0], Ok(())),
        ("2 states and 0 symbols", [2, 0, 2, 4, 0], Ok(())),
    ];
    let mut mismatches: Vec<String> = Vec::new();
    for (what, [states, symbols, start, transition, emission], expected) in rows {
        let observed = HmmModel::new(
            states,
            symbols,
            vec![1u8; start],
            vec![1u8; transition],
            vec![1u8; emission],
        )
        .map(|_| ());
        if observed != expected {
            mismatches.push(format!(
                "{what}: observed {observed:?}, expected {expected:?}"
            ));
        }
    }
    let wide = 1usize << (usize::BITS / 2);
    let rows: Vec<(&str, usize, Checked)> = vec![
        (
            "2^(usize::BITS / 2) states with a start of that length",
            wide,
            Err(HmmError::TableSizeOverflow {
                table: "transition",
            }),
        ),
        (
            "2^(usize::BITS / 2) states with a start of 0 entries",
            0,
            Err(length("start", wide, 0)),
        ),
    ];
    for (what, start, expected) in rows {
        let observed =
            HmmModel::new(wide, 2, vec![[0u8; 0]; start], Vec::new(), Vec::new()).map(|_| ());
        if observed != expected {
            mismatches.push(format!(
                "{what}: observed {observed:?}, expected {expected:?}"
            ));
        }
    }
    finish(&mismatches);
}

#[test]
fn new_keeps_each_table_and_checks_no_entry() -> anyhow::Result<()> {
    let model = HmmModel::new(2, 3, vec![-1, 0], vec![1, 2, 3, 4], vec![5, 6, 7, 8, 9, 10])?;
    let observed = (
        model.states(),
        model.symbols(),
        model.start(),
        model.transition(),
        model.emission(),
    );
    let expected: (usize, usize, &[i32], &[i32], &[i32]) =
        (2, 3, &[-1, 0], &[1, 2, 3, 4], &[5, 6, 7, 8, 9, 10]);
    assert!(
        observed == expected,
        "states, symbols, start, transition and emission: observed {observed:?}, expected {expected:?}"
    );
    Ok(())
}

#[test]
fn hmm_errors_have_their_texts() {
    let rows = [
        (
            HmmError::TableLength {
                table: "transition",
                expected: 4,
                found: 6,
            },
            "the table transition holds 6 entries, and its size is 4",
        ),
        (
            HmmError::TableSizeOverflow { table: "emission" },
            "the size of the table emission overflows usize",
        ),
        (HmmError::NoSymbols, "the list of symbols is empty"),
        (
            HmmError::Symbol {
                index: 1,
                symbol: 3,
                symbols: 2,
            },
            "the symbol 3 at the position 1 is not below 2",
        ),
    ];
    let mismatches: Vec<String> = rows
        .iter()
        .filter_map(|(error, expected)| {
            let observed = error.to_string();
            (observed != *expected)
                .then(|| format!("{error:?}: observed {observed:?}, expected {expected:?}"))
        })
        .collect();
    finish(&mismatches);
}

#[test]
fn to_graph_rejects_an_empty_list_and_a_symbol_out_of_range() -> anyhow::Result<()> {
    let model = HmmModel::new(2, 3, vec![1u8; 2], vec![1u8; 4], vec![1u8; 6])?;
    let no_symbol = HmmModel::new(2, 0, vec![1u8; 2], vec![1u8; 4], Vec::new())?;
    let symbol = |index, symbol, symbols| HmmError::Symbol {
        index,
        symbol,
        symbols,
    };
    let rows: Vec<(&str, &HmmModel<u8>, &[usize], Checked)> = vec![
        (
            "3 symbols, the list []",
            &model,
            &[],
            Err(HmmError::NoSymbols),
        ),
        ("3 symbols, the list [2]", &model, &[2], Ok(())),
        (
            "3 symbols, the list [3]",
            &model,
            &[3],
            Err(symbol(0, 3, 3)),
        ),
        (
            "3 symbols, the list [0, 3, 5]",
            &model,
            &[0, 3, 5],
            Err(symbol(1, 3, 3)),
        ),
        (
            "3 symbols, the list [2, 0, usize::MAX]",
            &model,
            &[2, 0, usize::MAX],
            Err(symbol(2, usize::MAX, 3)),
        ),
        (
            "0 symbols, the list []",
            &no_symbol,
            &[],
            Err(HmmError::NoSymbols),
        ),
        (
            "0 symbols, the list [0]",
            &no_symbol,
            &[0],
            Err(symbol(0, 0, 0)),
        ),
    ];
    let mut mismatches: Vec<String> = Vec::new();
    for (what, model, symbols, expected) in rows {
        let observed = model.to_graph(symbols).map(|_| ());
        if observed != expected {
            mismatches.push(format!(
                "{what}: observed {observed:?}, expected {expected:?}"
            ));
        }
    }
    finish(&mismatches);
    Ok(())
}

#[test]
fn to_graph_gives_the_factors_in_order() -> anyhow::Result<()> {
    let model = HmmModel::new(
        2,
        2,
        vec![0.5, 0.5],
        vec![0.9, 0.1, 0.2, 0.8],
        vec![0.3, 0.7, 0.6, 0.4],
    )?;
    let graph = model.to_graph(&[1, 0, 1])?;
    let observed = parts(&graph)?;
    let expected: Parts<f64> = (
        vec![2, 2, 2],
        vec![
            (vec![0], vec![0.5, 0.5]),
            (vec![0, 1], vec![0.9, 0.1, 0.2, 0.8]),
            (vec![1, 2], vec![0.9, 0.1, 0.2, 0.8]),
            (vec![0], vec![0.7, 0.4]),
            (vec![1], vec![0.3, 0.6]),
            (vec![2], vec![0.7, 0.4]),
        ],
    );
    assert!(
        observed == expected,
        "the symbols [1, 0, 1]: observed {observed:?}, expected {expected:?}"
    );
    let tree = graph.is_tree()?;
    assert!(
        tree,
        "the symbols [1, 0, 1]: observed is_tree = {tree}, expected true"
    );

    let observed = parts(&model.to_graph(&[1])?)?;
    let expected: Parts<f64> = (
        vec![2],
        vec![(vec![0], vec![0.5, 0.5]), (vec![0], vec![0.7, 0.4])],
    );
    assert!(
        observed == expected,
        "the symbols [1]: observed {observed:?}, expected {expected:?}"
    );
    Ok(())
}

#[test]
fn to_graph_reads_the_column_of_each_symbol() -> anyhow::Result<()> {
    let wide = HmmModel::new(
        2,
        3,
        vec![1u8, 2],
        vec![3, 4, 5, 6],
        vec![10, 11, 12, 20, 21, 22],
    )?;
    let observed = parts(&wide.to_graph(&[2, 0])?)?;
    let expected: Parts<u8> = (
        vec![2, 2],
        vec![
            (vec![0], vec![1, 2]),
            (vec![0, 1], vec![3, 4, 5, 6]),
            (vec![0], vec![12, 22]),
            (vec![1], vec![10, 20]),
        ],
    );
    assert!(
        observed == expected,
        "2 states and 3 symbols, the symbols [2, 0]: observed {observed:?}, expected {expected:?}"
    );

    let tall = HmmModel::new(
        3,
        2,
        vec![1u8, 2, 3],
        vec![1; 9],
        vec![10, 11, 20, 21, 30, 31],
    )?;
    let observed = parts(&tall.to_graph(&[1])?)?;
    let expected: Parts<u8> = (
        vec![3],
        vec![(vec![0], vec![1, 2, 3]), (vec![0], vec![11, 21, 31])],
    );
    assert!(
        observed == expected,
        "3 states and 2 symbols, the symbols [1]: observed {observed:?}, expected {expected:?}"
    );
    Ok(())
}
