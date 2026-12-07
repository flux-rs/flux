#![feature(rustc_private)]

extern crate rustc_driver;

use std::{env, fs, io, panic, process::ExitCode};

use flux_config::{
    self as config,
    flags::{self, EXIT_FAILURE},
};
use flux_driver::callbacks::FluxCallbacks;
use flux_middle::metrics;
use rustc_driver::{catch_fatal_errors, compiler_entrypoint};

mod logger;

fn main() -> ExitCode {
    if !config::verify() {
        return rustc_driver::main();
    }

    // Ordinary diagnostics are handled by catch_fatal_errors inside run().
    // Report only panics that escape verification, then preserve the original unwind.
    let result = panic::catch_unwind(run).unwrap_or_else(|payload| {
        if let Some(path) = env::var_os(config::FLUX_CRASH_MARKER) {
            if let Ok(file) = fs::File::create_new(path)
                && let Some(location) = flux_common::bug::take_crash()
            {
                let _ = serde_json::to_writer(file, &location);
            }
        }
        panic::resume_unwind(payload)
    });
    match result {
        Ok(exit_code) => exit_code,
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> io::Result<ExitCode> {
    logger::install()?;

    // Remove all flux arguments
    let mut args: Vec<String> = env::args().filter(|arg| !flags::is_flux_arg(arg)).collect();

    // Report an error when passing `-C incremental=..` because that makes the borrow checker
    // to not run and we fail to retrieve the mir.
    let mut is_codegen = false;
    for arg in &args {
        if arg.starts_with("-C") || arg.starts_with("--codegen") {
            is_codegen = true;
        } else {
            if is_codegen && arg.starts_with("incremental=") {
                eprintln!("error: `flux-driver` cannot be called with `-C incremental=val`\n");
                std::process::exit(EXIT_FAILURE);
            }
            is_codegen = false;
        }
    }

    // Crates like `core` already enable `register_tool`. Let explicit lint flags take precedence.
    args.insert(1, "-Aduplicate-features".to_string());
    args.push("-Coverflow-checks=off".to_string());
    args.push("-Zcrate-attr=feature(register_tool, custom_inner_attributes)".to_string());
    args.push("-Zcrate-attr=register_tool(flux)".to_string());
    args.push("-Zcrate-attr=register_tool(flux_tool)".to_string());
    args.push("--cfg=flux".to_string());

    let start = std::time::Instant::now();
    let result = catch_fatal_errors(move || {
        compiler_entrypoint(&args, &mut FluxCallbacks);
    });
    if config::summary() && result.is_ok() {
        metrics::print_summary(start.elapsed())?;
    };
    Ok(if result.is_ok() { ExitCode::SUCCESS } else { ExitCode::FAILURE })
}
