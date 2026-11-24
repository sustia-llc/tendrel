//! The four inputs that `FactorGraph::new` rejects, one for each variant of `GraphError`.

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
fn table_size_overflow_is_rejected() {
    let observed = FactorGraph::new(vec![usize::MAX, 2], vec![(vec![0, 1], Vec::<u8>::new())]);
    check(&observed, &GraphError::TableSizeOverflow { factor: 0 });
}
