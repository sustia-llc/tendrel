//! `joint_state` and `brute_force_conditional` on graphs over `Exact`, and `brute_force_conditional` on two graphs over the carrier `NoThird`. `joint_state_on_exact` holds, for the chain and for the pair, column 0 of the state against hand values and the state against `Kernel::state` with those hand values, on the object of three factors of 2 elements for the chain and on the tensor of `FinObj::new(2)` and `FinObj::new(3)` for the pair, and the error on the chain with a zero factor. `brute_force_conditional_on_exact` holds three rows of hand values on the chain, the column for one variable as the evidence and the query, the uniform column at evidence of mass 0 on the chain with a zero row, the errors `UnknownValue`, `Rules(UnknownVariable)` for the evidence and for the variable, and `Rules(ZeroSum)`, and three calls with two errors each. `a_negative_table_gives_a_peluang_error` holds the error `Peluang(NegativeWeight)` of `joint_state` and of `brute_force_conditional` on two chains with a negative entry: at the output 6 for the table `[1, 2, 3, -4]` on `[0, 1]`, where the total is `278/105`, and at the output 0 for the table `[1, 2, 3, -40]`, where the total is `-1018/105`. `zero_mass_above_the_query_position` holds, on the chain with a zero column, the column of variable 0 for the evidence 0 at variable 1, and the uniform column `[1/2, 1/2]` for the evidence 1 at variable 1, which has the mass 0. `zero_mass_with_a_query_of_cardinality_three` holds the uniform column `[1/3, 1/3, 1/3]` and one column of hand values on the pair with a zero row, for evidence at variable 0, and on the pair with a zero column, for evidence at variable 1. `a_carrier_with_no_uniform_weight_gives_a_peluang_error` holds, on the pair with a zero row over the carrier `NoThird`, whose `Prob::div_checked` is `None` for the divisor 3, the error `Peluang(NoUniformWeight { card: 3 })` for the evidence 1 at variable 0, which has the mass 0, and, on the chain with a zero row over `NoThird`, the uniform column `[1/2, 1/2]` of variable 2 for the evidence 1 at variable 0, which has the mass 0, and the column `[189/319, 130/319]` for the evidence 0 there. `reference_error_texts` holds the text of `Rules` on two errors, of `Peluang` on `NegativeWeight` and of `UnknownValue`. The chain has three variables of cardinality 2, with the table `[1, 2, 3, 4]` on `[0, 1]` and the table `[1/2, 1/3, 1/5, 1/7]` on `[1, 2]`. The chain with a zero row has the table `[1, 2, 0, 0]` on `[0, 1]`, the chain with a zero column has the table `[1, 0, 3, 0]` there, and the chain with a zero factor has the table `[0, 0, 0, 0]` there. The pair has the cardinalities `[2, 3]` and one factor on `[0, 1]` with the table `[1/2, 1/3, 1/5, 2, 3, 5]`. The pair with a zero row has the table `[1/2, 1/3, 1/5, 0, 0, 0]` there, and the pair with a zero column has the cardinalities `[3, 2]` and the table `[1/2, 0, 1/3, 0, 1/5, 0]` on `[0, 1]`. Each variable identifier comes from T3, which has four variables.

use peluang::finset::FinObj;
use peluang::kernel::Kernel;
use peluang::prob::Prob;
use tendrel_core::{Exact, ProbCarrier, Semiring};
use tendrel_graph::{FactorGraph, VarId};
use tendrel_rules::{ReferenceError, RulesError, brute_force_conditional, joint_state};

fn q(numer: i64, denom: i64) -> Exact {
    Exact::new(numer.into(), denom.into())
}

fn ints(values: &[i64]) -> Vec<Exact> {
    values.iter().map(|&value| q(value, 1)).collect()
}

fn show(values: &[Exact]) -> String {
    let parts: Vec<String> = values.iter().map(ToString::to_string).collect();
    format!("[{}]", parts.join(", "))
}

fn show_result(result: &Result<Vec<Exact>, ReferenceError>) -> String {
    match result {
        Ok(values) => format!("Ok({})", show(values)),
        Err(error) => format!("Err({error:?})"),
    }
}

/// The scopes of the chain, with the table `first` at factor 0 and the table `[1/2, 1/3, 1/5, 1/7]` at factor 1.
fn chain_with_factor_0(first: &[i64]) -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        vec![2, 2, 2],
        vec![
            (vec![0, 1], ints(first)),
            (vec![1, 2], vec![q(1, 2), q(1, 3), q(1, 5), q(1, 7)]),
        ],
    )?)
}

/// The pair: two variables with the cardinalities `[2, 3]`, and one factor on `[0, 1]` with the table `[1/2, 1/3, 1/5, 2, 3, 5]`.
fn pair() -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        vec![2, 3],
        vec![(
            vec![0, 1],
            vec![q(1, 2), q(1, 3), q(1, 5), q(2, 1), q(3, 1), q(5, 1)],
        )],
    )?)
}

/// Two variables with the cardinalities `cardinalities`, and one factor on `[0, 1]` with the table `table`.
fn pair_with(cardinalities: [usize; 2], table: Vec<Exact>) -> anyhow::Result<FactorGraph<Exact>> {
    Ok(FactorGraph::new(
        cardinalities.to_vec(),
        vec![(vec![0, 1], table)],
    )?)
}

/// The identifier of the variable at `position` of T3: four variables with the cardinalities `[2, 3, 2, 2]`, factor 0 on `[2, 0, 1]`, factor 1 on `[3, 1]` and factor 2 on `[0]`.
fn id_of_t3(position: usize) -> anyhow::Result<VarId> {
    let t3 = FactorGraph::new(
        vec![2, 3, 2, 2],
        vec![
            (
                vec![2, 0, 1],
                ints(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]),
            ),
            (vec![3, 1], ints(&[2, 1, 3, 1, 4, 2])),
            (vec![0], ints(&[3, 5])),
        ],
    )?;
    t3.variables()
        .nth(position)
        .ok_or_else(|| anyhow::anyhow!("T3 has no variable {position}"))
}

/// Fails when `observed` is not `Ok` of the entries `expected`.
fn check_column(label: &str, observed: &Result<Vec<Exact>, ReferenceError>, expected: &[Exact]) {
    assert!(
        matches!(observed, Ok(values) if values.as_slice() == expected),
        "{label}: observed {}, expected Ok({})",
        show_result(observed),
        show(expected)
    );
}

/// Fails when `observed` is not `Err` of an error for which `is_expected` holds. `expected` is the debug text of that error.
fn check_error<T: core::fmt::Debug>(
    label: &str,
    observed: &Result<T, ReferenceError>,
    expected: &str,
    is_expected: impl Fn(&ReferenceError) -> bool,
) {
    assert!(
        matches!(observed, Err(error) if is_expected(error)),
        "{label}: observed {observed:?}, expected Err({expected})"
    );
}

fn is_unknown_variable(error: &ReferenceError, position: usize) -> bool {
    matches!(
        error,
        ReferenceError::Rules(RulesError::UnknownVariable { variable }) if *variable == position
    )
}

fn is_unknown_value_2_at_0(error: &ReferenceError) -> bool {
    matches!(
        error,
        ReferenceError::UnknownValue {
            variable: 0,
            value: 2
        }
    )
}

fn is_zero_sum(error: &ReferenceError) -> bool {
    matches!(error, ReferenceError::Rules(RulesError::ZeroSum))
}

fn is_negative_weight(error: &ReferenceError, at: usize) -> bool {
    matches!(
        error,
        ReferenceError::Peluang(peluang::error::Error::NegativeWeight { input: 0, output })
            if *output == at
    )
}

/// A carrier over `Exact`. Each method of `Semiring`, of `ProbCarrier` and of `Prob` gives the result of `Exact` on the held values, except `Prob::div_checked`, which is `None` when the divisor is 3. For the divisor 3 it breaks the contract of `Prob::div_checked`, which is `None` for the divisor zero and for no other divisor.
#[derive(Debug, Clone, PartialEq)]
struct NoThird(Exact);

impl Semiring for NoThird {
    fn zero() -> Self {
        Self(<Exact as Semiring>::zero())
    }

    fn one() -> Self {
        Self(<Exact as Semiring>::one())
    }

    fn add(&self, other: &Self) -> Self {
        Self(<Exact as Semiring>::add(&self.0, &other.0))
    }

    fn mul(&self, other: &Self) -> Self {
        Self(<Exact as Semiring>::mul(&self.0, &other.0))
    }
}

impl ProbCarrier for NoThird {
    fn div_checked(&self, other: &Self) -> Option<Self> {
        <Exact as ProbCarrier>::div_checked(&self.0, &other.0).map(Self)
    }
}

impl Prob for NoThird {
    fn zero() -> Self {
        Self(<Exact as Prob>::zero())
    }

    fn one() -> Self {
        Self(<Exact as Prob>::one())
    }

    fn add(&self, other: &Self) -> Self {
        Self(<Exact as Prob>::add(&self.0, &other.0))
    }

    fn mul(&self, other: &Self) -> Self {
        Self(<Exact as Prob>::mul(&self.0, &other.0))
    }

    fn div_checked(&self, other: &Self) -> Option<Self> {
        if other.0 == q(3, 1) {
            return None;
        }
        <Exact as Prob>::div_checked(&self.0, &other.0).map(Self)
    }

    fn is_nonneg(&self) -> bool {
        <Exact as Prob>::is_nonneg(&self.0)
    }

    fn approx_eq(&self, other: &Self) -> bool {
        <Exact as Prob>::approx_eq(&self.0, &other.0)
    }
}

#[test]
fn joint_state_on_exact() -> anyhow::Result<()> {
    let chain = chain_with_factor_0(&[1, 2, 3, 4])?;
    let with_a_zero_factor = chain_with_factor_0(&[0, 0, 0, 0])?;
    let over_the_total = [
        q(105, 1132),
        q(35, 566),
        q(21, 283),
        q(15, 283),
        q(315, 1132),
        q(105, 566),
        q(42, 283),
        q(30, 283),
    ];
    let two = FinObj::new(2);
    let object = two.tensor(&two)?.tensor(&two)?;
    let expected = Kernel::state(object, over_the_total.to_vec())?;
    let pair = pair()?;
    let of_the_pair = [
        q(15, 331),
        q(10, 331),
        q(6, 331),
        q(60, 331),
        q(90, 331),
        q(150, 331),
    ];
    let expected_of_the_pair = Kernel::state(
        FinObj::new(2).tensor(&FinObj::new(3))?,
        of_the_pair.to_vec(),
    )?;

    let cases = [
        ("chain", &chain, over_the_total.as_slice(), &expected),
        ("pair", &pair, of_the_pair.as_slice(), &expected_of_the_pair),
    ];
    for (label, graph, hand, expected) in cases {
        let observed = joint_state(graph);
        let column = observed.as_ref().map(|state| state.column(0));
        assert!(
            matches!(column, Ok(Some(values)) if values == hand),
            "{label}, column 0 of joint_state: observed {column:?}, expected Ok(Some({}))",
            show(hand)
        );
        assert!(
            matches!(&observed, Ok(state) if state == expected),
            "{label}, joint_state against Kernel::state on the hand values: observed {observed:?}, expected Ok({expected:?})"
        );
    }
    check_error(
        "chain with a zero factor, joint_state",
        &joint_state(&with_a_zero_factor),
        "Rules(ZeroSum)",
        is_zero_sum,
    );
    Ok(())
}

#[test]
fn brute_force_conditional_on_exact() -> anyhow::Result<()> {
    let chain = chain_with_factor_0(&[1, 2, 3, 4])?;
    let with_a_zero_row = chain_with_factor_0(&[1, 2, 0, 0])?;
    let with_a_zero_factor = chain_with_factor_0(&[0, 0, 0, 0])?;
    let pair = pair()?;
    let ids = [id_of_t3(0)?, id_of_t3(1)?, id_of_t3(2)?];
    let (at_2, at_3) = (id_of_t3(2)?, id_of_t3(3)?);

    let rows: [(&str, usize, usize, usize, Vec<Exact>); 4] = [
        ("H1", 0, 0, 2, vec![q(189, 319), q(130, 319)]),
        ("H2", 2, 1, 0, vec![q(13, 46), q(33, 46)]),
        ("H3", 2, 1, 1, vec![q(14, 23), q(9, 23)]),
        ("of one variable", 1, 0, 1, ints(&[1, 0])),
    ];
    for (row, e, y, v, hand) in &rows {
        check_column(
            &format!("chain, row {row}, evidence {y} at variable {e}, variable {v}"),
            &brute_force_conditional(&chain, ids[*e], *y, ids[*v]),
            hand,
        );
    }
    for v in [2usize, 0] {
        check_column(
            &format!("chain with a zero row, evidence 1 at variable 0, variable {v}"),
            &brute_force_conditional(&with_a_zero_row, ids[0], 1, ids[v]),
            &[q(1, 2), q(1, 2)],
        );
    }

    check_error(
        "chain, value 2 at variable 0, variable 2",
        &brute_force_conditional(&chain, ids[0], 2, ids[2]),
        "UnknownValue { variable: 0, value: 2 }",
        is_unknown_value_2_at_0,
    );
    check_error(
        "chain, evidence at the position 3, variable 0",
        &brute_force_conditional(&chain, at_3, 0, ids[0]),
        "Rules(UnknownVariable { variable: 3 })",
        |error| is_unknown_variable(error, 3),
    );
    check_error(
        "chain, evidence 0 at variable 0, variable at the position 3",
        &brute_force_conditional(&chain, ids[0], 0, at_3),
        "Rules(UnknownVariable { variable: 3 })",
        |error| is_unknown_variable(error, 3),
    );
    check_error(
        "chain with a zero factor, evidence 0 at variable 0, variable 2",
        &brute_force_conditional(&with_a_zero_factor, ids[0], 0, ids[2]),
        "Rules(ZeroSum)",
        is_zero_sum,
    );

    check_error(
        "pair, evidence at the position 3 and variable at the position 2",
        &brute_force_conditional(&pair, at_3, 0, at_2),
        "Rules(UnknownVariable { variable: 3 })",
        |error| is_unknown_variable(error, 3),
    );
    check_error(
        "chain, value 2 at variable 0 and variable at the position 3",
        &brute_force_conditional(&chain, ids[0], 2, at_3),
        "Rules(UnknownVariable { variable: 3 })",
        |error| is_unknown_variable(error, 3),
    );
    check_error(
        "chain with a zero factor, value 2 at variable 0, variable 2",
        &brute_force_conditional(&with_a_zero_factor, ids[0], 2, ids[2]),
        "UnknownValue { variable: 0, value: 2 }",
        is_unknown_value_2_at_0,
    );
    Ok(())
}

#[test]
fn a_negative_table_gives_a_peluang_error() -> anyhow::Result<()> {
    let ids = [id_of_t3(0)?, id_of_t3(1)?, id_of_t3(2)?];
    let cases = [
        ("chain with the entry -4", [1, 2, 3, -4], 6usize),
        ("chain with the entry -40", [1, 2, 3, -40], 0),
    ];
    for (label, first, output) in cases {
        let graph = chain_with_factor_0(&first)?;
        let expected = format!("Peluang(NegativeWeight {{ input: 0, output: {output} }})");
        check_error(
            &format!("{label}, joint_state"),
            &joint_state(&graph),
            &expected,
            |error| is_negative_weight(error, output),
        );
        check_error(
            &format!("{label}, evidence 0 at variable 0, variable 2"),
            &brute_force_conditional(&graph, ids[0], 0, ids[2]),
            &expected,
            |error| is_negative_weight(error, output),
        );
    }
    Ok(())
}

#[test]
fn zero_mass_above_the_query_position() -> anyhow::Result<()> {
    let with_a_zero_column = chain_with_factor_0(&[1, 0, 3, 0])?;
    let ids = [id_of_t3(0)?, id_of_t3(1)?];
    check_column(
        "chain with a zero column, evidence 0 at variable 1, variable 0",
        &brute_force_conditional(&with_a_zero_column, ids[1], 0, ids[0]),
        &[q(1, 4), q(3, 4)],
    );
    check_column(
        "chain with a zero column, evidence 1 at variable 1, variable 0",
        &brute_force_conditional(&with_a_zero_column, ids[1], 1, ids[0]),
        &[q(1, 2), q(1, 2)],
    );
    Ok(())
}

#[test]
fn zero_mass_with_a_query_of_cardinality_three() -> anyhow::Result<()> {
    let with_a_zero_row = pair_with(
        [2, 3],
        vec![q(1, 2), q(1, 3), q(1, 5), q(0, 1), q(0, 1), q(0, 1)],
    )?;
    let with_a_zero_column = pair_with(
        [3, 2],
        vec![q(1, 2), q(0, 1), q(1, 3), q(0, 1), q(1, 5), q(0, 1)],
    )?;
    let ids = [id_of_t3(0)?, id_of_t3(1)?];
    let over_the_total = [q(15, 31), q(10, 31), q(6, 31)];
    let uniform = [q(1, 3), q(1, 3), q(1, 3)];
    check_column(
        "pair with a zero row, evidence 0 at variable 0, variable 1",
        &brute_force_conditional(&with_a_zero_row, ids[0], 0, ids[1]),
        &over_the_total,
    );
    check_column(
        "pair with a zero row, evidence 1 at variable 0, variable 1",
        &brute_force_conditional(&with_a_zero_row, ids[0], 1, ids[1]),
        &uniform,
    );
    check_column(
        "pair with a zero column, evidence 0 at variable 1, variable 0",
        &brute_force_conditional(&with_a_zero_column, ids[1], 0, ids[0]),
        &over_the_total,
    );
    check_column(
        "pair with a zero column, evidence 1 at variable 1, variable 0",
        &brute_force_conditional(&with_a_zero_column, ids[1], 1, ids[0]),
        &uniform,
    );
    Ok(())
}

#[test]
fn a_carrier_with_no_uniform_weight_gives_a_peluang_error() -> anyhow::Result<()> {
    let table = [q(1, 2), q(1, 3), q(1, 5), q(0, 1), q(0, 1), q(0, 1)];
    let with_a_zero_row = FactorGraph::new(
        vec![2, 3],
        vec![(vec![0, 1], table.into_iter().map(NoThird).collect())],
    )?;
    let ids = [id_of_t3(0)?, id_of_t3(1)?];
    let column = |value: usize| -> Result<Vec<Exact>, ReferenceError> {
        let weights = brute_force_conditional(&with_a_zero_row, ids[0], value, ids[1])?;
        Ok(weights.into_iter().map(|weight| weight.0).collect())
    };
    check_error(
        "pair with a zero row over NoThird, evidence 1 at variable 0, variable 1",
        &column(1).map(|values| show(&values)),
        "Peluang(NoUniformWeight { card: 3 })",
        |error| {
            matches!(
                error,
                ReferenceError::Peluang(peluang::error::Error::NoUniformWeight { card: 3 })
            )
        },
    );
    let chain_with_a_zero_row = FactorGraph::new(
        vec![2, 2, 2],
        vec![
            (
                vec![0, 1],
                ints(&[1, 2, 0, 0]).into_iter().map(NoThird).collect(),
            ),
            (
                vec![1, 2],
                [q(1, 2), q(1, 3), q(1, 5), q(1, 7)]
                    .into_iter()
                    .map(NoThird)
                    .collect(),
            ),
        ],
    )?;
    let last = id_of_t3(2)?;
    let chain_column = |value: usize| -> Result<Vec<Exact>, ReferenceError> {
        let weights = brute_force_conditional(&chain_with_a_zero_row, ids[0], value, last)?;
        Ok(weights.into_iter().map(|weight| weight.0).collect())
    };
    check_column(
        "chain with a zero row over NoThird, evidence 1 at variable 0, variable 2",
        &chain_column(1),
        &[q(1, 2), q(1, 2)],
    );
    check_column(
        "chain with a zero row over NoThird, evidence 0 at variable 0, variable 2",
        &chain_column(0),
        &[q(189, 319), q(130, 319)],
    );
    Ok(())
}

#[test]
fn reference_error_texts() {
    let cases = [
        (
            ReferenceError::Rules(RulesError::ZeroSum),
            "the sum of the values is zero, or a value has no quotient by the sum",
        ),
        (
            ReferenceError::Rules(RulesError::UnknownVariable { variable: 3 }),
            "the graph has no variable 3",
        ),
        (
            ReferenceError::Peluang(peluang::error::Error::NegativeWeight {
                input: 0,
                output: 6,
            }),
            "kernel weight at input 0, output 6 fails is_nonneg",
        ),
        (
            ReferenceError::UnknownValue {
                variable: 0,
                value: 2,
            },
            "the variable 0 has no value 2",
        ),
    ];
    let failures: Vec<String> = cases
        .iter()
        .filter(|(error, expected)| error.to_string() != *expected)
        .map(|(error, expected)| {
            format!(
                "{error:?}: observed {:?}, expected {expected:?}",
                error.to_string()
            )
        })
        .collect();
    assert!(
        failures.is_empty(),
        "{} mismatch(es):\n{}",
        failures.len(),
        failures.join("\n")
    );
}
