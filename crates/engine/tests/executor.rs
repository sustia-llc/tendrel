//! The executor: the names of its threads and the count of its jobs, the thread count of `new` and of `with_num_threads(0)` against a pool from a new rayon builder, a `submit` whose job runs with no poll of the future, a future of `submit` that another thread polls after the borrow of the executor ended, and a `run` that makes no submit before its first poll.

mod common;

use std::sync::Arc;
use std::sync::mpsc;
use std::thread;

use common::{Failures, LIMIT, block_on, payload_text};
use tendrel_engine::Executor;
use tokio_rayon::rayon;

/// The name of the calling thread and the thread count of the rayon pool of the calling thread.
fn name_and_count() -> (Option<String>, usize) {
    (
        thread::current().name().map(str::to_owned),
        rayon::current_num_threads(),
    )
}

#[test]
fn thread_names_and_count() -> anyhow::Result<()> {
    let one = Executor::with_num_threads(1)?;
    let four = Executor::with_num_threads(4)?;
    let mut failures = Failures::default();
    failures.same("pool of 1: submitted() at the build", &one.submitted(), &0);
    failures.same(
        "pool of 1: thread name and thread count that a job reads",
        &block_on(one.run(name_and_count)),
        &(Some("tendrel-exec-0".to_owned()), 1),
    );
    failures.same("pool of 1: submitted() after one run", &one.submitted(), &1);
    let (name, count) = block_on(four.run(name_and_count));
    let names: Vec<String> = (0..4)
        .map(|index| format!("tendrel-exec-{index}"))
        .collect();
    failures.same(
        "pool of 4: the thread name that a job reads is one of tendrel-exec-0 to tendrel-exec-3",
        &name.as_ref().map(|name| names.contains(name)),
        &Some(true),
    );
    failures.same("pool of 4: thread count that a job reads", &count, &4);
    failures.finish()
}

#[test]
fn new_has_the_default_thread_count() -> anyhow::Result<()> {
    let expected = rayon::ThreadPoolBuilder::new()
        .build()?
        .current_num_threads();
    let executor = Executor::new()?;
    let zero = Executor::with_num_threads(0)?;
    let mut failures = Failures::default();
    failures.same("new: submitted() at the build", &executor.submitted(), &0);
    let (name, count) = block_on(executor.run(name_and_count));
    let (_, of_zero) = block_on(zero.run(name_and_count));
    failures.same(
        "new: the thread name that a job reads starts with tendrel-exec-",
        &name
            .as_deref()
            .map(|name| name.starts_with("tendrel-exec-")),
        &Some(true),
    );
    failures.same(
        "new: thread count that a job reads, against the thread count of a pool from a new rayon builder",
        &count,
        &expected,
    );
    failures.same(
        "with_num_threads(0): thread count that a job reads, against the thread count of a pool from a new rayon builder",
        &of_zero,
        &expected,
    );
    failures.same("new: submitted() after one run", &executor.submitted(), &1);
    failures.finish()
}

#[test]
fn submit_gives_the_job_to_the_pool_with_no_poll() -> anyhow::Result<()> {
    let executor = Executor::with_num_threads(1)?;
    let (sender, receiver) = mpsc::channel();
    let future = executor.submit(move || {
        let sent = sender.send(7).is_ok();
        (sent, 8)
    });
    let mut failures = Failures::default();
    failures.same(
        "submit: submitted() right after the call",
        &executor.submitted(),
        &1,
    );
    failures.same(
        "submit: value that the job sent before a poll of the future",
        &receiver.recv_timeout(LIMIT),
        &Ok(7),
    );
    failures.same("submit: value of the future", &block_on(future), &(true, 8));
    failures.same(
        "submit: submitted() after the value",
        &executor.submitted(),
        &1,
    );
    failures.finish()
}

#[test]
fn future_of_submit_outlives_the_borrow() -> anyhow::Result<()> {
    let executor = Arc::new(Executor::with_num_threads(1)?);
    let future = {
        let local = Arc::clone(&executor);
        local.submit(|| 41 + 1)
    };
    let value = thread::spawn(move || block_on(future))
        .join()
        .map_err(|payload| {
            anyhow::anyhow!(
                "the thread that polls the future panicked with the text `{}`",
                payload_text(payload.as_ref())
            )
        })?;
    let mut failures = Failures::default();
    failures.same(
        "D7 value of a future of submit, polled on another thread after the borrow ended",
        &value,
        &42,
    );
    failures.finish()
}

#[test]
fn run_makes_no_submit_before_its_first_poll() -> anyhow::Result<()> {
    let executor = Executor::with_num_threads(1)?;
    let future = executor.run(|| 5);
    let mut failures = Failures::default();
    failures.same(
        "run: submitted() before the first poll",
        &executor.submitted(),
        &0,
    );
    failures.same("run: value", &block_on(future), &5);
    failures.same(
        "run: submitted() after the value",
        &executor.submitted(),
        &1,
    );
    failures.finish()
}
