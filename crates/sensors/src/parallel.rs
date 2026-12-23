//! A map over a slice on scoped threads.

use std::num::NonZeroUsize;
use std::panic::resume_unwind;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

use crate::SensorsError;

/// The values of `f` at the entries of `items`, in the order of `items`, computed on at most `threads` threads. When `f` fails at some entries, it is the error at the first of them. A panic of `f` is a panic of the call.
pub(crate) fn map<T: Sync, R: Send>(
    threads: NonZeroUsize,
    items: &[T],
    f: impl Fn(&T) -> Result<R, SensorsError> + Sync,
) -> Result<Vec<R>, SensorsError> {
    let next = AtomicUsize::new(0);
    let work = || {
        let mut found = Vec::new();
        loop {
            let position = next.fetch_add(1, Ordering::Relaxed);
            let Some(item) = items.get(position) else {
                return found;
            };
            found.push((position, f(item)));
        }
    };
    let mut found: Vec<(usize, Result<R, SensorsError>)> = thread::scope(|scope| {
        let workers: Vec<_> = (0..threads.get().min(items.len()))
            .map(|_| scope.spawn(work))
            .collect();
        workers
            .into_iter()
            .flat_map(|worker| worker.join().unwrap_or_else(|panic| resume_unwind(panic)))
            .collect()
    });
    found.sort_by_key(|(position, _)| *position);
    found.into_iter().map(|(_, value)| value).collect()
}
