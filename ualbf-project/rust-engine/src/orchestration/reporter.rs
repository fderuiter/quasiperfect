use std::sync::atomic::AtomicBool;
use std::sync::Arc;

const STDOUT_REPORTER_CAPACITY: usize = 1024;
pub(super) const STDOUT_REPORTER_MAX_BATCH: usize = 256;

pub(super) type StdoutReporter = (
    crossbeam_channel::Sender<crate::events::SearchEvent>,
    std::thread::JoinHandle<()>,
);

pub(super) fn run_buffered_reporter_loop<W, F>(
    rx: crossbeam_channel::Receiver<crate::events::SearchEvent>,
    mut acquire_writer: F,
    max_batch: usize,
) where
    W: std::io::Write,
    F: FnMut() -> W,
{
    use std::io::{BufWriter, Write};
    let batch_limit = max_batch.max(1);
    while let Ok(first) = rx.recv() {
        let mut buf = BufWriter::new(acquire_writer());
        if let Ok(json) = serde_json::to_string(&first) {
            let _ = writeln!(buf, "{}", json);
        }
        let mut batch_count = 1usize;
        while batch_count < batch_limit {
            match rx.try_recv() {
                Ok(next) => {
                    if let Ok(json) = serde_json::to_string(&next) {
                        let _ = writeln!(buf, "{}", json);
                    }
                    batch_count += 1;
                }
                Err(_) => break,
            }
        }
        let _ = buf.flush();
    }
}

pub(super) fn spawn_stdout_reporter() -> StdoutReporter {
    let (tx, rx) =
        crossbeam_channel::bounded::<crate::events::SearchEvent>(STDOUT_REPORTER_CAPACITY);
    let handle = std::thread::spawn(move || {
        let stdout = std::io::stdout();
        run_buffered_reporter_loop(rx, || stdout.lock(), STDOUT_REPORTER_MAX_BATCH);
    });
    (tx, handle)
}

pub(super) fn join_stdout_reporter(stdout_reporter: &mut Option<StdoutReporter>) {
    if let Some((tx, handle)) = stdout_reporter.take() {
        drop(tx);
        let _ = handle.join();
    }
}

pub(crate) fn register_shutdown_signals() -> Arc<AtomicBool> {
    let shutdown_flag = Arc::new(AtomicBool::new(false));
    #[cfg(unix)]
    {
        let _ =
            signal_hook::flag::register(signal_hook::consts::SIGINT, Arc::clone(&shutdown_flag));
        let _ =
            signal_hook::flag::register(signal_hook::consts::SIGTERM, Arc::clone(&shutdown_flag));
    }
    shutdown_flag
}
