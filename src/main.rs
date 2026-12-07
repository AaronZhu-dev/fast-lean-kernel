use fast_lean_kernel::types::KernelOutcome;
use std::env;
use std::io::{self, Read};
use std::process;

fn main() {
    // Support both stdin (`checker < "$IN"`) and path argument (`checker "$IN"`).
    let args: Vec<String> = env::args().collect();
    let outcome = if let Some(path) = args.get(1) {
        fast_lean_kernel::kernel::decl::check_file(path)
    } else if let Ok(in_path) = env::var("IN") {
        fast_lean_kernel::kernel::decl::check_file(&in_path)
    } else {
        let mut buf = Vec::new();
        if let Err(e) = io::stdin().read_to_end(&mut buf) {
            eprintln!("I/O error reading stdin: {e}");
            process::abort();
        }
        fast_lean_kernel::kernel::decl::check_ndjson_bytes(&buf)
    };

    match outcome {
        KernelOutcome::Accepted => process::exit(0),
        KernelOutcome::Rejected(err) => {
            eprintln!("REJECTED: {err}");
            process::exit(1);
        }
        KernelOutcome::Declined(reason) => {
            eprintln!("DECLINED: {reason}");
            process::exit(2);
        }
    }
}
