use super::*;
use std::collections::HashMap;
use std::env;
use std::sync::Mutex;

pub(super) static TEST_MUTEX: Mutex<()> = Mutex::new(());

mod bounds_and_modes;
mod cli_and_env;
mod json_config;
mod validation_rules;
