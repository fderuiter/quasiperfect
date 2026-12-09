use pyo3::prelude::*;
use pyo3::types::{PyDict, PyList};

use crate::certificate::{verify_certificate_core, CertificateValidationError};
use crate::continuity::compute_path_continuity;
use crate::tcb::{
    compute_core_tcb_file_digests, compute_verified_core_hash_runtime,
    compute_verified_extension_hash_runtime,
};
use crate::verus::compute_verus_hashes;

fn serde_to_py<'py>(py: Python<'py>, value: &serde_json::Value) -> PyResult<Bound<'py, PyAny>> {
    use pyo3::IntoPyObject;
    match value {
        serde_json::Value::Null => Ok(py.None().into_bound(py)),
        serde_json::Value::Bool(b) => {
            let py_val = (*b).into_pyobject(py)?;
            Ok(py_val.as_any().clone())
        }
        serde_json::Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                let py_val = i.into_pyobject(py)?;
                Ok(py_val.as_any().clone())
            } else if let Some(u) = n.as_u64() {
                let py_val = u.into_pyobject(py)?;
                Ok(py_val.as_any().clone())
            } else if let Some(f) = n.as_f64() {
                let py_val = f.into_pyobject(py)?;
                Ok(py_val.as_any().clone())
            } else {
                Err(pyo3::exceptions::PyValueError::new_err(
                    "Invalid number value",
                ))
            }
        }
        serde_json::Value::String(s) => {
            let py_val = s.as_str().into_pyobject(py)?;
            Ok(py_val.as_any().clone())
        }
        serde_json::Value::Array(arr) => {
            let list = PyList::new(py, Vec::<Bound<'py, PyAny>>::new())?;
            for val in arr {
                list.append(serde_to_py(py, val)?)?;
            }
            Ok(list.as_any().clone())
        }
        serde_json::Value::Object(obj) => {
            let dict = PyDict::new(py);
            for (k, v) in obj {
                dict.set_item(k, serde_to_py(py, v)?)?;
            }
            Ok(dict.as_any().clone())
        }
    }
}

#[pyfunction]
#[pyo3(signature = (cert_json_str, trusted_public_key=None, expected_manifest_hash=None))]
pub fn validate_certificate<'py>(
    py: Python<'py>,
    cert_json_str: &str,
    trusted_public_key: Option<&str>,
    expected_manifest_hash: Option<&str>,
) -> PyResult<Bound<'py, PyAny>> {
    use pyo3::exceptions::{PyException, PyValueError};

    // Null-byte check before parsing
    if cert_json_str.contains('\0') {
        return Err(PyValueError::new_err(
            "Null byte detected in certificate content",
        ));
    }

    // Resolve expected trusted public key from argument or environment variable
    let env_key = std::env::var("UALBF_TRUSTED_PUBLIC_KEY").ok();
    let trusted_key_str = match trusted_public_key.filter(|k| !k.trim().is_empty()) {
        Some(k) => k.trim(),
        None => match env_key.as_deref().filter(|k| !k.trim().is_empty()) {
            Some(k) => k.trim(),
            None => {
                return Err(PyValueError::new_err(
                    "ERROR: No trusted public key is pinned (UALBF_TRUSTED_PUBLIC_KEY not set).",
                ));
            }
        },
    };

    let verified = verify_certificate_core(cert_json_str, trusted_key_str, expected_manifest_hash)
        .map_err(|e| match e {
            CertificateValidationError::Input(msg) => PyValueError::new_err(msg),
            CertificateValidationError::Runtime(msg) => PyException::new_err(msg),
        })?;

    // Return PyObject/PyDict directly to Python
    serde_to_py(py, &verified.cert)
}

#[pyfunction]
pub fn hash_tcb(repo_root: &str) -> PyResult<String> {
    use pyo3::exceptions::PyException;
    let path = std::path::Path::new(repo_root);
    compute_verified_core_hash_runtime(path)
        .map_err(|e| PyException::new_err(format!("Failed to hash TCB: {}", e)))
}

#[pyfunction]
pub fn list_tcb_files(repo_root: &str) -> PyResult<Vec<(String, String)>> {
    use pyo3::exceptions::PyException;
    let path = std::path::Path::new(repo_root);
    let digests = compute_core_tcb_file_digests(path)
        .map_err(|e| PyException::new_err(format!("Failed to list TCB files: {}", e)))?;
    Ok(digests.into_iter().map(|d| (d.file, d.checksum)).collect())
}

#[pyfunction]
pub fn hash_extension_tcb(repo_root: &str) -> PyResult<String> {
    use pyo3::exceptions::PyException;
    let path = std::path::Path::new(repo_root);
    compute_verified_extension_hash_runtime(path)
        .map_err(|e| PyException::new_err(format!("Failed to hash extension TCB: {}", e)))
}

#[pyfunction]
pub fn check_path_continuity(path_ranges_json: &str) -> PyResult<String> {
    use pyo3::exceptions::PyValueError;
    compute_path_continuity(path_ranges_json).map_err(PyValueError::new_err)
}

/// Strips comments and docstrings, preserving string and character literals.

#[pyfunction]
#[pyo3(name = "compute_verus_hashes")]
pub fn compute_verus_hashes_py(
    content: &str,
) -> PyResult<std::collections::HashMap<String, String>> {
    Ok(compute_verus_hashes(content))
}

#[pymodule]
fn verification_lib(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(validate_certificate, m)?)?;
    m.add_function(wrap_pyfunction!(hash_tcb, m)?)?;
    m.add_function(wrap_pyfunction!(list_tcb_files, m)?)?;
    m.add_function(wrap_pyfunction!(hash_extension_tcb, m)?)?;
    m.add_function(wrap_pyfunction!(check_path_continuity, m)?)?;
    m.add_function(wrap_pyfunction!(compute_verus_hashes_py, m)?)?;
    Ok(())
}
