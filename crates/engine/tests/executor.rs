//! The executor: the names of its threads and the count of its jobs, the thread count of `new` and of `with_num_threads`, a `submit` whose job runs with no poll of the future, a future of `submit` that another thread polls after the borrow of the executor ended, and a `run` that makes no submit before its first poll.

mod common;

use std::num::NonZero;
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
    let mut failures = Failures::default();
    failures.same("pool of 1: submitted() at the build", &one.submitted(), &0);
    failures.same(
        "pool of 1: thread name and thread count that a job reads",
        &block_on(one.run(name_and_count)),
        &(Some("tendrel-exec-0".to_owned()), 1),
    );
    failures.same("pool of 1: submitted() after one run", &one.submitted(), &1);
    let four = Executor::with_num_threads(4)?;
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

/// The value of the environment variable `name` as a `usize`, or `None` when the variable is not set or its text is not a `usize`.
fn count_from(name: &str) -> Option<usize> {
    std::env::var(name)
        .ok()
        .and_then(|text| text.parse::<usize>().ok())
}

/// The thread count that rayon-core 1.13.0 gives a pool whose builder has a thread count of 0, by `rayon-core-1.13.0/src/lib.rs:458-486` and `rayon-core-1.13.0/src/registry.rs:246`: the value of `RAYON_NUM_THREADS` when it is 1 or more; in other cases the value of `RAYON_RS_NUM_CPUS` when it is 1 or more and `RAYON_NUM_THREADS` is not 0; in other cases `std::thread::available_parallelism()`, or 1 when that call is `Err`. The result is at most `rayon::max_num_threads()`.
fn default_thread_count() -> usize {
    let parallelism = || thread::available_parallelism().map_or(1, NonZero::get);
    let count = match count_from("RAYON_NUM_THREADS") {
        Some(0) => parallelism(),
        Some(count) => count,
        None => match count_from("RAYON_RS_NUM_CPUS") {
            Some(count) if count > 0 => count,
            _ => parallelism(),
        },
    };
    count.min(rayon::max_num_threads())
}

#[test]
fn new_has_the_default_thread_count() -> anyhow::Result<()> {
    let expected = default_thread_count();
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
        "new: thread count that a job reads, against the rule of rayon-core for a builder with a count of 0",
        &count,
        &expected,
    );
    failures.same(
        "with_num_threads(0): thread count that a job reads, against the rule of rayon-core for a builder with a count of 0",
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
