//! The witnesses of the six message rows: three single rule calls on the chain, one round on the pair, and one round and three rounds on the chain.

use tendrel_rules::{factor_to_variable, variable_to_factor};

use crate::common::{Report, fac, q, var};
use crate::fixtures::{chain, pair};

/// THEOREM_MAP: Tendrel.toVar_step_chain_zero_one
#[test]
fn factor_rule_on_chain_factor_zero() -> anyhow::Result<()> {
    let g = chain()?;
    let (f0, v1) = (fac(&g, 0)?, var(&g, 1)?);
    let mut report = Report::default();
    report.value(
        "chain, f0→v1, [5, 1/3] from variable 0",
        &factor_to_variable(&g, f0, v1, &[&[q(5, 1), q(1, 3)]]),
        &[q(6, 1), q(34, 3)],
    );
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.toVar_step_chain_one_two
#[test]
fn factor_rule_on_chain_factor_one() -> anyhow::Result<()> {
    let g = chain()?;
    let (f1, v2) = (fac(&g, 1)?, var(&g, 2)?);
    let mut report = Report::default();
    report.value(
        "chain, f1→v2, [4, 6] from variable 1",
        &factor_to_variable(&g, f1, v2, &[&[q(4, 1), q(6, 1)]]),
        &[q(16, 5), q(46, 21)],
    );
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.toFactor_step_chain_one_one
#[test]
fn variable_rule_on_chain_variable_one() -> anyhow::Result<()> {
    let g = chain()?;
    let gi = g.incidence()?;
    let (v1, f1) = (var(&g, 1)?, fac(&g, 1)?);
    let mut report = Report::default();
    report.value(
        "chain, v1→f1, [4, 6] from factor 0",
        &variable_to_factor(&g, &gi, v1, f1, &[&[q(4, 1), q(6, 1)]]),
        &[q(4, 1), q(6, 1)],
    );
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.toVar_iterate_one_pair_false
#[test]
fn one_round_on_the_pair() -> anyhow::Result<()> {
    let g = pair()?;
    let gi = g.incidence()?;
    let (v0, v1, f0) = (var(&g, 0)?, var(&g, 1)?, fac(&g, 0)?);
    let mut report = Report::default();
    let v1_f0 = variable_to_factor(&g, &gi, v1, f0, &[]);
    report.value(
        "pair, v1→f0, no message",
        &v1_f0,
        &[q(1, 1), q(1, 1), q(1, 1)],
    );
    let f0_v0 = v1_f0.and_then(|message| factor_to_variable(&g, f0, v0, &[&message]));
    report.value(
        "pair, f0→v0, the v1→f0 result",
        &f0_v0,
        &[q(31, 30), q(10, 1)],
    );
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.toVar_iterate_one_chain_two
#[test]
fn one_round_on_the_chain() -> anyhow::Result<()> {
    let g = chain()?;
    let (f1, v2) = (fac(&g, 1)?, var(&g, 2)?);
    let mut report = Report::default();
    report.value(
        "chain, f1→v2, the unit message from variable 1",
        &factor_to_variable(&g, f1, v2, &[&[q(1, 1), q(1, 1)]]),
        &[q(7, 10), q(10, 21)],
    );
    report.finish();
    Ok(())
}

/// THEOREM_MAP: Tendrel.toVar_iterate_three_chain_two
#[test]
fn three_rounds_on_the_chain() -> anyhow::Result<()> {
    let g = chain()?;
    let gi = g.incidence()?;
    let (v0, v1, v2) = (var(&g, 0)?, var(&g, 1)?, var(&g, 2)?);
    let (f0, f1) = (fac(&g, 0)?, fac(&g, 1)?);
    let mut report = Report::default();
    let v0_f0 = variable_to_factor(&g, &gi, v0, f0, &[]);
    report.value("chain, v0→f0, no message", &v0_f0, &[q(1, 1), q(1, 1)]);
    let f0_v1 = v0_f0.and_then(|message| factor_to_variable(&g, f0, v1, &[&message]));
    report.value(
        "chain, f0→v1, the v0→f0 result",
        &f0_v1,
        &[q(4, 1), q(6, 1)],
    );
    let v1_f1 = f0_v1.and_then(|message| variable_to_factor(&g, &gi, v1, f1, &[&message]));
    report.value(
        "chain, v1→f1, the f0→v1 result",
        &v1_f1,
        &[q(4, 1), q(6, 1)],
    );
    let f1_v2 = v1_f1.and_then(|message| factor_to_variable(&g, f1, v2, &[&message]));
    report.value(
        "chain, f1→v2, the v1→f1 result",
        &f1_v2,
        &[q(16, 5), q(46, 21)],
    );
    report.finish();
    Ok(())
}
