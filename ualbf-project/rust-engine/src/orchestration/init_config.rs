use crate::policy;
use crate::startup::{EXIT_RUNTIME_IO_ERROR, EXIT_SUCCESS};
use std::fs;

pub(super) fn write_starter_config_file(path: &std::path::Path, json: &str) -> Result<(), String> {
    use std::io::Write;
    let mut file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(|e| {
            if e.kind() == std::io::ErrorKind::AlreadyExists {
                format!(
                    "Refusing to overwrite existing configuration file '{}'; remove it or choose a different path.",
                    path.display()
                )
            } else {
                format!(
                    "Failed to create starter configuration file '{}': {}",
                    path.display(),
                    e
                )
            }
        })?;
    file.write_all(json.as_bytes())
        .and_then(|_| file.write_all(b"\n"))
        .map_err(|e| {
            format!(
                "Failed to write starter configuration file '{}': {}",
                path.display(),
                e
            )
        })
}

pub(super) fn run_init_config_mode(target: &str, mode: Option<crate::cli::EngineModeArg>) -> ! {
    let mode_str = mode.map_or("standalone", crate::cli::EngineModeArg::as_str);
    let starter = policy::ConfigFile::starter_for_mode(mode_str);
    let json = match starter.to_json_pretty() {
        Ok(json) => json,
        Err(e) => {
            eprintln!("ERROR: Failed to serialize starter configuration: {}", e);
            std::process::exit(EXIT_RUNTIME_IO_ERROR);
        }
    };

    if target == "-" {
        println!("{}", json);
        std::process::exit(EXIT_SUCCESS);
    }

    let path = std::path::Path::new(target);
    if let Err(err) = write_starter_config_file(path, &json) {
        eprintln!("ERROR: {}", err);
        std::process::exit(EXIT_RUNTIME_IO_ERROR);
    }
    println!("Wrote starter {} configuration to {}", mode_str, target);
    std::process::exit(EXIT_SUCCESS);
}
