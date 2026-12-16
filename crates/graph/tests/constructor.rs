//! Inputs that `FactorGraph::new` rejects: one for each variant of `GraphError`, a scope that names a variable at two positions in a row, a table that is longer than a table size above 0, and four that each hold two defects and pin the order of the checks.

use tendrel_graph::{FactorGraph, GraphError};

type Built = Result<FactorGraph<u8>, GraphError>;

fn check(observed: &Built, expected: &GraphError) {
    assert!(
        observed.as_ref().err() == Some(expected),
        "observed {observed:?}, expected Err({expected:?})"
    );
}

#[test]
fn unknown_variable_is_rejected() {
    let observed = FactorGraph::new(
        vec![2, 3],
        vec![(vec![0, 1], vec![1u8; 6]), (vec![0, 5], vec![1u8; 2])],
    );
    check(
        &observed,
        &GraphError::UnknownVariable {
            factor: 1,
            variable: 5,
        },
    );
}

#[test]
fn repeated_variable_is_rejected() {
    let observed = FactorGraph::new(
        vec![2, 3],
        vec![(vec![0, 1], vec![1u8; 6]), (vec![1, 0, 1], vec![1u8; 18])],
    );
    check(
        &observed,
        &GraphError::RepeatedVariable {
            factor: 1,
            variable: 1,
        },
    );
}

#[test]
fn table_length_is_rejected() {
    let observed = FactorGraph::new(
        vec![2, 3],
        vec![(vec![0, 1], vec![1u8; 6]), (vec![1, 0], vec![1u8; 5])],
    );
    check(
        &observed,
        &GraphError::TableLength {
            factor: 1,
            expected: 6,
            found: 5,
        },
    );
}

#[test]
fn a_variable_at_two_positions_in_a_row_is_rejected() {
    let observed = FactorGraph::new(
        vec![2, 3],
        vec![(vec![0, 1], vec![1u8; 6]), (vec![1, 1], vec![1u8; 9])],
    );
    check(
        &observed,
        &GraphError::RepeatedVariable {
            factor: 1,
            variable: 1,
        },
    );
}

#[test]
fn a_table_longer_than_its_size_is_rejected() {
    let observed = FactorGraph::new(
        vec![2, 3],
        vec![(vec![0, 1], vec![1u8; 6]), (vec![1, 0], vec![1u8; 7])],
    );
    check(
        &observed,
        &GraphError::TableLength {
            factor: 1,
            expected: 6,
            found: 7,
        },
    );
}

#[test]
fn table_size_overflow_is_rejected() {
    let observed = FactorGraph::new(vec![usize::MAX, 2], vec![(vec![0, 1], Vec::<u8>::new())]);
    check(&observed, &GraphError::TableSizeOverflow { factor: 0 });
}

#[test]
fn check_order_is_pinned() {
    let observed: Built = FactorGraph::new(vec![2, 3], vec![(vec![0, 0, 5], vec![])]);
    let expected = GraphError::RepeatedVariable {
        factor: 0,
        variable: 0,
    };
    assert!(
        observed.as_ref().err() == Some(&expected),
        "scope [0, 0, 5]: observed {observed:?}, expected Err({expected:?})"
    );

    let observed: Built = FactorGraph::new(vec![2, 3], vec![(vec![0, 5, 0], vec![])]);
    let expected = GraphError::UnknownVariable {
        factor: 0,
        variable: 5,
    };
    assert!(
        observed.as_ref().err() == Some(&expected),
        "scope [0, 5, 0]: observed {observed:?}, expected Err({expected:?})"
    );

    let observed: Built = FactorGraph::new(vec![usize::MAX, 2], vec![(vec![0, 1, 1], vec![])]);
    let expected = GraphError::RepeatedVariable {
        factor: 0,
        variable: 1,
    };
    assert!(
        observed.as_ref().err() == Some(&expected),
        "cardinalities [usize::MAX, 2], scope [0, 1, 1]: observed {observed:?}, expected Err({expected:?})"
    );

    let observed: Built = FactorGraph::new(
        vec![2, 3],
        vec![(vec![0, 1], vec![1u8; 5]), (vec![9], vec![1u8])],
    );
    let expected = GraphError::TableLength {
        factor: 0,
        expected: 6,
        found: 5,
    };
    assert!(
        observed.as_ref().err() == Some(&expected),
        "factor 0 with a table of 5 entries, factor 1 with scope [9]: observed {observed:?}, expected Err({expected:?})"
    );
}
