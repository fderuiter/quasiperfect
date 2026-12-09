#[derive(serde::Serialize, serde::Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct RangeWorkUnit {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub partition: Option<String>,
    pub start_bound: Vec<u64>,
    pub end_bound: Vec<u64>,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub struct ContinuityResult {
    pub is_continuous: bool,
    pub gaps: Vec<RangeWorkUnit>,
}

fn check_single_partition_continuity(
    mut ranges: Vec<RangeWorkUnit>,
    partition: Option<&str>,
) -> (bool, Vec<RangeWorkUnit>) {
    // Sort ranges lexicographically by start_bound, then by end_bound
    ranges.sort_by(|a, b| match a.start_bound.cmp(&b.start_bound) {
        std::cmp::Ordering::Equal => a.end_bound.cmp(&b.end_bound),
        other => other,
    });

    let mut gaps: Vec<RangeWorkUnit> = Vec::new();
    let mut is_continuous = true;
    let part_opt = partition.map(|s| s.to_string());

    if ranges.is_empty() {
        is_continuous = false;
        gaps.push(RangeWorkUnit {
            partition: part_opt,
            start_bound: vec![],
            end_bound: vec![],
        });
    } else {
        if !ranges[0].start_bound.is_empty() {
            is_continuous = false;
            gaps.push(RangeWorkUnit {
                partition: part_opt.clone(),
                start_bound: vec![],
                end_bound: ranges[0].start_bound.clone(),
            });
        }

        for i in 0..ranges.len() - 1 {
            let current_end = &ranges[i].end_bound;
            let next_start = &ranges[i + 1].start_bound;
            if current_end != next_start {
                is_continuous = false;
                if current_end < next_start {
                    gaps.push(RangeWorkUnit {
                        partition: part_opt.clone(),
                        start_bound: current_end.clone(),
                        end_bound: next_start.clone(),
                    });
                }
            }
        }

        if let Some(last_range) = ranges.last() {
            if !last_range.end_bound.is_empty() {
                is_continuous = false;
                gaps.push(RangeWorkUnit {
                    partition: part_opt,
                    start_bound: last_range.end_bound.clone(),
                    end_bound: vec![],
                });
            }
        }
    }

    (is_continuous, gaps)
}

pub fn compute_path_continuity(path_ranges_json: &str) -> Result<String, String> {
    let val: serde_json::Value = serde_json::from_str(path_ranges_json)
        .map_err(|e| format!("Failed to parse path ranges JSON: {}", e))?;
    if let Some(arr) = val.as_array() {
        for item in arr {
            if let Some(m) = item.get("math_interruptions") {
                let count = m
                    .as_u64()
                    .or_else(|| m.as_i64().map(|i| i as u64))
                    .unwrap_or(0);
                if count > 0 {
                    return Err(format!(
                        "Validation error: path range contains non-zero math_interruptions ({})",
                        count
                    ));
                }
            }
        }
    }

    let ranges: Vec<RangeWorkUnit> = serde_json::from_value(val)
        .map_err(|e| format!("Failed to parse path ranges JSON: {}", e))?;

    let has_partitioned = ranges.iter().any(|r| r.partition.is_some());

    let (is_continuous, gaps) = if has_partitioned {
        let mut div3 = Vec::new();
        let mut cop3 = Vec::new();
        for r in ranges {
            match r.partition.as_deref() {
                Some("divisible_by_3") => div3.push(r),
                Some("coprime_to_3") => cop3.push(r),
                Some(other) => {
                    return Err(format!(
                        "Validation error: unknown mod-3 partition '{}'",
                        other
                    ));
                }
                None => {
                    return Err(
                        "Validation error: mixed partitioned and unpartitioned path ranges"
                            .to_string(),
                    );
                }
            }
        }
        let (ok_div3, mut gaps_div3) =
            check_single_partition_continuity(div3, Some("divisible_by_3"));
        let (ok_cop3, gaps_cop3) = check_single_partition_continuity(cop3, Some("coprime_to_3"));
        gaps_div3.extend(gaps_cop3);
        (ok_div3 && ok_cop3, gaps_div3)
    } else {
        check_single_partition_continuity(ranges, None)
    };

    let result = ContinuityResult {
        is_continuous,
        gaps,
    };

    serde_json::to_string(&result).map_err(|e| format!("Failed to serialize gaps JSON: {}", e))
}
