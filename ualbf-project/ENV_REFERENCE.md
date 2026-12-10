<!-- AUTO-GENERATED from env_manifest.json. DO NOT EDIT. -->
# Environment Variable Reference

This reference is automatically generated from `env_manifest.json` (validated against `env_manifest.schema.json`).
To regenerate after updating `env_manifest.json`, run `make verify-sync` from the ualbf-project directory.

| Variable | Type | Default | Status | Description |
|---|---|---|---|---|
| `LEAN_SYSROOT` | path | `null` | Active | Path to the mandatory Lean toolchain sysroot directory required for standard engine builds |
| `MOCK_LEAN` | boolean | `null` | Active | Bypasses external Lean binary invocation during tests by enabling mock verification |
| `UALBF_ALLOW_LOGIC_MISMATCH` | boolean | `null` | Active | Allows execution to proceed despite logic or manifest hash mismatch during certificate verification |
| `UALBF_ALLOW_MISSING_SOURCES` | boolean | `null` | Active | Allows certificate verification without requiring local Lean 4 proof source files |
| `UALBF_CERT_PATH` | path | `null` | Active | Custom path to the formal certificate JSON file for ingest and verification |
| `UALBF_CHECKPOINT_INTERVAL_SEC` | integer | `30` | Active | Periodic checkpoint flush interval in seconds during standalone and controller execution |
| `UALBF_CHECKPOINT_PATH` | path | `"checkpoint.json"` | Active | Path to the atomic JSON checkpoint file used for crash-safe standalone and controller resume |
| `UALBF_CLUSTER_TOKEN` | string | `""` | Active | Shared authentication token used for distributed controller and worker cluster RPCs |
| `UALBF_CONFIG` | path | `null` | Active | Path to a JSON configuration file supplying default engine parameters overridden by environment variables and CLI flags |
| `UALBF_CONTROLLER_ADDR` | string | `"127.0.0.1:8080"` | Active | Network bind or target address for the distributed search controller |
| `UALBF_DETERMINISTIC_SEED` | integer | `null` | Active | Optional deterministic RNG seed for reproducible trace sampling |
| `UALBF_DRAIN_TIMEOUT_SEC` | integer | `30` | Active | Maximum time in seconds the distributed controller waits for active workers to finish draining after a stop signal |
| `UALBF_ENABLE_TRACE` | boolean | `false` | Active | Enables pruning trace recording to trace.jsonl in unsigned standalone builds |
| `UALBF_EXPORT_COMPONENTS` | boolean | `false` | Active | Enables buffered DATA|COMP| stdout telemetry export of retained Phase 1 sieve components (default off) |
| `UALBF_HEARTBEAT_INTERVAL_SEC` | integer | `5` | Active | Interval in seconds between distributed worker heartbeat messages |
| `UALBF_HEARTBEAT_TIMEOUT_SEC` | integer | `15` | Active | Timeout in seconds before a silent distributed worker is considered lost |
| `UALBF_IN_STAGING_WORKSPACE` | boolean | `null` | Active | Flag indicating execution within a staging workspace for audit checks |
| `UALBF_MAX_CERT_SIZE_MB` | float | `10.0` | Active | Maximum allowed formal certificate file size in megabytes |
| `UALBF_MAX_EXPONENT` | integer | `0` | Active | Maximum prime-power exponent considered in Phase 1 search space (0 = dynamically derived from target_bound) |
| `UALBF_MAX_SHARD_BYTES` | integer | `33554432` | Active | Maximum target serialized byte size per adaptive proof-tree shard before splitting into a sub-skeleton |
| `UALBF_MAX_SHARD_NODES` | integer | `200000` | Active | Maximum node count per adaptive proof-tree shard before splitting into a sub-skeleton |
| `UALBF_MIN_RIGOR` | float | `0.0` | Active | Minimum acceptable rigor level ratio required during certificate verification |
| `UALBF_MODE` | string | `"standalone"` | Active | Execution mode for the Rust search engine (standalone, controller, or worker) |
| `UALBF_NO_RESUME` | boolean | `false` | Active | Disables automatic resume from an existing standalone or controller checkpoint file and starts a fresh search |
| `UALBF_PREFIX_STOP_THRESHOLD` | integer | `100000000000` | Active | DFS search threshold where prefix construction stops when n_L exceeds this value |
| `UALBF_PROOF_MANIFEST` | path | `null` | Active | Custom path to the proof manifest JSON file containing theorem verification checksums |
| `UALBF_PROOF_MODE` | string | `"pure"` | Active | Proof enforcement mode for prime-factor lower bounds (pure or axiomatic) |
| `UALBF_PROOF_TREE_BUNDLE_DIR` | path | `null` | Active | Output directory for distributed or standalone adaptive proof-tree certificate bundles |
| `UALBF_SAMPLING_RATE` | float | `null` | Active | Optional sampling rate for probabilistic trace event recording |
| `UALBF_SHARD_DEPTH` | integer | `2` | Active | Initial skeleton split depth used when emitting adaptive proof-tree certificate bundles |
| `UALBF_SIDECAR_PATH` | path | `"overflow_sidecar.log"` | Active | Path to the overflow sidecar log file hashed into the formal exhaustion certificate |
| `UALBF_SIDECAR_RHO_BUDGET` | integer | `200000` | Active | Maximum Pollard's rho iterations per restart during bounded sidecar resolution |
| `UALBF_SIEVE_LIMIT` | integer | `0` | Active | Number of primes evaluated in Phase 1 CRT tensor sieve (0 = dynamically derived from prefix_stop_threshold and target_bound) |
| `UALBF_SIGNING_KEY_PATH` | path | `null` | Active | Path to the persistent Ed25519 private signing key file (32 raw bytes or 64 hex characters) used to sign formal exhaustion certificates |
| `UALBF_SKIP_CERT` | boolean | `false` | Active | Explicitly opt out of formal Ed25519 certificate generation (allows running builds compiled with --no-default-features) |
| `UALBF_STATUS_ADDR` | string | `null` | Active | Optional bind address (host:port) for the read-only HTTP status endpoint in controller mode |
| `UALBF_STATUS_INTERVAL_SEC` | integer | `30` | Active | Interval in seconds between periodic ControllerStatus progress summaries in controller mode |
| `UALBF_TARGET_MAX_LOG10` | integer | `43` | Active | Upper bound log10 exponent for search space (N < 10^max) |
| `UALBF_TARGET_MIN_LOG10` | integer | `37` | Active | Lower bound log10 exponent for search space (N > 10^min) |
| `UALBF_THREADS` | integer | `null` | Active | Maximum number of Rayon worker threads for parallel search (null = use all available host cores) |
| `UALBF_TRIAL_DIVISION_LIMIT` | integer | `10000000` | Active | Trial division search limit used when attempting small prime factor discovery during search branch expansion |
| `UALBF_TRUSTED_PUBLIC_KEY` | string | `null` | Active | Hex-encoded Ed25519 public key pinned for formal certificate signature verification |
| `UALBF_VALIDATOR_BIN` | path | `null` | Active | Path to a prebuilt Lean 4 proof-tree validator executable used when .lake/build/bin/validator is absent |
| `UALBF_VERIFY_SIDECAR` | path | `null` | Active | Path to an existing overflow sidecar log file to verify offline before exiting |
| `ALLOW_UNVERIFIED_BUILD` | boolean | `null` | Deprecated | Deprecated bypass flag for unverified builds; execution is halted if detected |
| `UALBF_ALLOW_UNVERIFIED_GPU` | boolean | `false` | Deprecated | Deprecated legacy GPU sieve flag; unverified GPU paths have been removed and all calculations run on the CPU |
| `UALBF_DUMMY_PAPER_CI` | boolean | `null` | Deprecated | Deprecated bypass flag for CI paper macro generation; execution is halted if detected |
| `UALBF_ENABLE_DIAGNOSTICS` | boolean | `null` | Deprecated | Removed no-op diagnostics flag; rejected at engine startup if set |
| `UALBF_FP_RATE` | float | `null` | Deprecated | Removed no-op false-positive rate flag; rejected at engine startup if set |
| `UALBF_SKIP_VALIDATION` | boolean | `null` | Deprecated | Deprecated bypass flag for certificate validation; execution is halted if detected |
