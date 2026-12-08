from verify_metadata import (
    strip_comments,
    find_construct,
    find_leaf_parameters,
    get_parameter_candidates,
    is_parameter_documented,
    is_backtick_valid,
    extract_backticks_with_lines,
    SUPERSCRIPTS,
    main as verify_metadata_main,
)


def test_strip_comments_rust():
    # Test single-line comment stripping
    rust_code = """
    // This is a comment
    fn main() {
        let x = 42; // line comment
    }
    """
    stripped = strip_comments(rust_code, "test.rs")
    assert "This is a comment" not in stripped
    assert "line comment" not in stripped
    assert "fn main()" in stripped
    assert "let x = 42;" in stripped


def test_strip_comments_rust_block():
    # Test block comment stripping (with nesting)
    rust_code = """
    /* Block comment
       with multiple lines */
    struct MyStruct {
        /* Nested /* block */ comment */
        y: u32,
    }
    """
    stripped = strip_comments(rust_code, "test.rs")
    assert "Block comment" not in stripped
    assert "Nested" not in stripped
    assert "struct MyStruct" in stripped
    assert "y: u32" in stripped


def test_strip_comments_rust_strings():
    # Test that comments inside string and char literals are not stripped
    rust_code = r"""
    fn test() {
        let s = "Keep this // comment string intact";
        let c = '/';
        let block_s = "Keep /* block */ comment";
    }
    """
    stripped = strip_comments(rust_code, "test.rs")
    assert "Keep this // comment string intact" in stripped
    assert "Keep /* block */ comment" in stripped


def test_strip_comments_lean():
    # Test single-line and block comment stripping in Lean
    lean_code = """
    -- This is a Lean single-line comment
    theorem my_theorem : 1 + 1 = 2 := by rfl
    /- This is a Lean block comment
       /- with nested block -/
       and more content -/
    def my_def := 42
    """
    stripped = strip_comments(lean_code, "test.lean")
    assert "Lean single-line comment" not in stripped
    assert "Lean block comment" not in stripped
    assert "nested block" not in stripped
    assert "theorem my_theorem" in stripped
    assert "def my_def" in stripped


def test_strip_comments_lean_strings():
    # Test string literal preservation in Lean
    lean_code = """
    def s := "Keep -- comment inside string"
    def multi := "Keep /- block -/ inside string"
    """
    stripped = strip_comments(lean_code, "test.lean")
    assert "Keep -- comment inside string" in stripped
    assert "Keep /- block -/ inside string" in stripped


def test_find_construct_rust():
    # Test construct finding in Rust
    code = """
    pub struct TargetStruct {
        x: u32,
    }
    fn target_fn() {}
    pub trait TargetTrait {}
    """
    stripped = strip_comments(code, "test.rs")
    assert find_construct(stripped, "TargetStruct", "test.rs") is True
    assert find_construct(stripped, "target_fn", "test.rs") is True
    assert find_construct(stripped, "TargetTrait", "test.rs") is True
    assert find_construct(stripped, "MissingStruct", "test.rs") is False


def test_find_construct_lean():
    # Test construct finding in Lean
    code = """
    theorem my_theorem : True := by trivial
    def my_definition := 123
    structure MyStructure where
      x : Nat
    """
    stripped = strip_comments(code, "test.lean")
    assert find_construct(stripped, "my_theorem", "test.lean") is True
    assert find_construct(stripped, "my_definition", "test.lean") is True
    assert find_construct(stripped, "MyStructure", "test.lean") is True
    assert find_construct(stripped, "missing_theorem", "test.lean") is False


def test_find_construct_namespace_qualified():
    # Test that namespaces are correctly handled by find_construct
    code = """
    namespace MyNamespace
    theorem my_theorem : True := by trivial
    end MyNamespace
    """
    stripped = strip_comments(code, "test.lean")
    assert find_construct(stripped, "MyNamespace.my_theorem", "test.lean") is True


def test_find_construct_commented_out_ignored():
    # Verify that commented-out constructs are ignored
    code = """
    // fn commented_out_rust() {}
    /*
    struct CommentedStruct {}
    */
    -- def commented_out_lean := 1
    /-
    theorem commented_theorem : True
    -/
    """
    stripped_rs = strip_comments(code, "test.rs")
    stripped_lean = strip_comments(code, "test.lean")

    assert find_construct(stripped_rs, "commented_out_rust", "test.rs") is False
    assert find_construct(stripped_rs, "CommentedStruct", "test.rs") is False
    assert find_construct(stripped_lean, "commented_out_lean", "test.lean") is False
    assert find_construct(stripped_lean, "commented_theorem", "test.lean") is False


def test_find_leaf_parameters():
    mock_data = {
        "top_param": 42,
        "nested": {
            "justification": "This should be ignored",
            "is_axiomatic": True,
            "citation": {"author": "Someone"},
            "valid_leaf": 3.14,
            "nested_again": {"inner_list": [1, 2, 3]},
        },
        "description": "Ignore this",
    }
    extracted = find_leaf_parameters(mock_data)
    assert "top_param" in extracted
    assert "nested.valid_leaf" in extracted
    assert "nested.nested_again.inner_list" in extracted
    assert "nested.justification" not in extracted
    assert "nested.is_axiomatic" not in extracted
    assert "nested.citation.author" not in extracted
    assert "description" not in extracted


def test_get_parameter_candidates():
    candidates = get_parameter_candidates("search_bounds.pollard_rho.batch_size")
    assert "search_bounds.pollard_rho.batch_size" in candidates
    assert "search_bounds_pollard_rho_batch_size" in candidates
    assert "pollard_rho_batch_size" in candidates
    assert "batch_size" in candidates
    assert "POLLARD_RHO_BATCH_SIZE" in candidates
    assert "BATCH_SIZE" in candidates


def test_is_parameter_documented():
    import textwrap

    doc_content = textwrap.dedent("""
        # Document
        We can document standard configurations here.
        
        ### POLLARD_RHO_BATCH_SIZE
        Description of batch size.
        
        Other parameter: `sieve_limit`.
        Some bold param: **max_exponent**.
        
        - active_prime_slots: a telemetry option.
    """)
    assert is_parameter_documented(doc_content, ["POLLARD_RHO_BATCH_SIZE"]) is True
    assert is_parameter_documented(doc_content, ["sieve_limit"]) is True
    assert is_parameter_documented(doc_content, ["max_exponent"]) is True
    assert is_parameter_documented(doc_content, ["active_prime_slots"]) is True
    assert is_parameter_documented(doc_content, ["missing_param"]) is False


def test_superscripts_mapping():
    assert SUPERSCRIPTS["⁰"] == "0"
    assert SUPERSCRIPTS["⁴"] == "4"
    assert SUPERSCRIPTS["³"] == "3"


def test_is_backtick_valid():
    repo_paths = {"sieve.rs", "ManifestConstants.lean", "README.md"}
    code_constructs = {"my_theorem", "my_fn"}
    valid_params = {"target_max_log10", "pollard_rho_batch_size"}

    # Common technology/names from SAFE_COMMON_WORDS
    assert is_backtick_valid("rust", repo_paths, code_constructs, valid_params) is True
    assert is_backtick_valid("lean", repo_paths, code_constructs, valid_params) is True
    assert is_backtick_valid("rayon", repo_paths, code_constructs, valid_params) is True

    # Real file references
    assert (
        is_backtick_valid("sieve.rs", repo_paths, code_constructs, valid_params) is True
    )
    assert (
        is_backtick_valid(
            "ManifestConstants.lean", repo_paths, code_constructs, valid_params
        )
        is True
    )

    # Active code constructs
    assert (
        is_backtick_valid("my_theorem", repo_paths, code_constructs, valid_params)
        is True
    )
    assert is_backtick_valid("my_fn", repo_paths, code_constructs, valid_params) is True

    # Active parameters
    assert (
        is_backtick_valid("target_max_log10", repo_paths, code_constructs, valid_params)
        is True
    )

    # Trailing slashes or attributes/keywords
    assert (
        is_backtick_valid("UALBF/Pure/", {"UALBF/Pure"}, code_constructs, valid_params)
        is True
    )
    assert (
        is_backtick_valid("@[export]", repo_paths, code_constructs, valid_params)
        is True
    )
    assert (
        is_backtick_valid("#[cfg(test)]", repo_paths, code_constructs, valid_params)
        is True
    )
    assert is_backtick_valid("def", repo_paths, code_constructs, valid_params) is True

    # Broken/invalid reference
    assert (
        is_backtick_valid("broken_ref", repo_paths, code_constructs, valid_params)
        is False
    )


def test_extract_backticks_with_lines(tmp_path):
    temp_file = tmp_path / "test_doc.md"
    temp_file.write_text("""
    # Header
    This is `item1` and `item2` here.
    ```rust
    ignore `item3` inside code block
    ```
    Another line with `item4`.
    """)
    items = extract_backticks_with_lines(str(temp_file))
    extracted_names = [item[0] for item in items]
    assert "item1" in extracted_names
    assert "item2" in extracted_names
    assert "item3" not in extracted_names
    assert "item4" in extracted_names


def test_extract_fqns_nested_namespaces():
    from verify_metadata import extract_fqns_from_lean_content

    lean_code = """
    namespace Outer
    namespace Inner
    def val := 1
    theorem my_thm : 1 = 1 := by rfl
    end Inner
    def top_val := 2
    end Outer
    def root_val := 3
    """
    fqns = extract_fqns_from_lean_content(lean_code)
    assert "Outer.Inner.val" in fqns
    assert "Outer.Inner.my_thm" in fqns
    assert "Outer.top_val" in fqns
    assert "root_val" in fqns
    assert "val" not in fqns


def test_extract_fqns_scope_stack_and_extended_keywords():
    from verify_metadata import extract_fqns_from_lean_content

    lean_code = """
    namespace MyNS
    section MySection
    def normal_def := 1
    opaque my_opaque : Nat := 2
    macro my_macro : term => `(1)
    syntax my_syntax : term
    elab my_elab : term => pure ()
    notation my_notation => 42
    mutual
      def mut_a : Nat := 1
      def mut_b : Nat := 2
    end
    end MySection
    def outer_def := 3
    end MyNS
    def global_def := 4
    """
    fqns = extract_fqns_from_lean_content(lean_code)
    assert "MyNS.normal_def" in fqns
    assert "MyNS.my_opaque" in fqns
    assert "MyNS.my_macro" in fqns
    assert "MyNS.my_syntax" in fqns
    assert "MyNS.my_elab" in fqns
    assert "MyNS.my_notation" in fqns
    assert "MyNS.mut_a" in fqns
    assert "MyNS.mut_b" in fqns
    assert "MyNS.outer_def" in fqns
    assert "global_def" in fqns
    # Confirm section name was not prepended to FQNs and closing section preserved outer namespace
    assert "MyNS.MySection.normal_def" not in fqns


def test_auditor_rejects_fake_qualified_module(tmp_path):
    import json
    from unittest.mock import patch, mock_open
    from auditor import check_documentation

    doc_path = tmp_path / "README.md"
    doc_path.write_text("""
    This is `UALBF.Engine.CyclotomicGraph.forced_inclusion` which is valid.
    This is `forced_inclusion` which is unqualified and valid.
    This is `FakeModule::forced_inclusion` which MUST be rejected!
    """)

    with patch("auditor.CORE_THEOREMS", []), patch(
        "auditor.os.walk", return_value=[]
    ), patch("auditor.check_lean_environment", return_value=True):

        with patch(
            "auditor.CORE_THEOREMS", ["UALBF.Engine.CyclotomicGraph.forced_inclusion"]
        ):
            docs_manifest_content = json.dumps({"README.md": "authoritative"})

            original_open = open

            def custom_open(file, *args, **kwargs):
                if "docs_manifest.json" in str(file):
                    return mock_open(read_data=docs_manifest_content)()
                if "README.md" in str(file):
                    return original_open(doc_path, *args, **kwargs)
                return original_open(file, *args, **kwargs)

            with patch("builtins.open", custom_open), patch(
                "auditor.os.path.exists", return_value=True
            ):
                with patch("sys.stderr") as mock_stderr:
                    result = check_documentation({"verus_hashes": {}})

                    assert result is False

                    error_calls = [
                        call[0][0]
                        for call in mock_stderr.write.call_args_list
                        if call[0]
                    ]
                    full_error_output = "".join(error_calls)

                    assert (
                        "Invalid code symbol: 'FakeModule::forced_inclusion'"
                        in full_error_output
                    )
                    assert (
                        "Invalid code symbol: 'forced_inclusion'"
                        not in full_error_output
                    )


def test_find_construct_strict_and_fallback():
    lean_code = """
    namespace MyNamespace
    def my_theorem := True
    end MyNamespace
    """
    assert find_construct(lean_code, "MyNamespace.my_theorem", "test.lean") is True
    # Bypasses leaf-level fallback completely for qualified references containing '.'
    assert find_construct(lean_code, "WrongNamespace.my_theorem", "test.lean") is False
    # Preserves fallback for unqualified references
    assert find_construct(lean_code, "my_theorem", "test.lean") is True


def test_check_documentation_fqn_rules(tmp_path):
    import json
    from unittest.mock import patch, mock_open
    from auditor import check_documentation

    doc_path = tmp_path / "README.md"
    doc_path.write_text("""
    This is `MyNamespace.my_theorem` which is valid.
    This is `unrelated_theorem` which is unqualified and valid because it's in a namespace.
    This is `WrongNamespace.my_theorem` which is invalid and must be flagged!
    This is `MyNamespace.deleted_theorem` which is invalid and must be flagged!
    """)

    with patch("auditor.CORE_THEOREMS", []), patch(
        "auditor.os.walk", return_value=[]
    ), patch("auditor.check_lean_environment", return_value=True):

        with patch(
            "auditor.CORE_THEOREMS",
            ["MyNamespace.my_theorem", "Outer.unrelated_theorem"],
        ):
            docs_manifest_content = json.dumps({"README.md": "authoritative"})

            original_open = open

            def custom_open(file, *args, **kwargs):
                if "docs_manifest.json" in str(file):
                    return mock_open(read_data=docs_manifest_content)()
                if "README.md" in str(file):
                    return original_open(doc_path, *args, **kwargs)
                return original_open(file, *args, **kwargs)

            with patch("builtins.open", custom_open), patch(
                "auditor.os.path.exists", return_value=True
            ):
                with patch("sys.stderr") as mock_stderr:
                    result = check_documentation({"verus_hashes": {}})

                    assert result is False

                    error_calls = [
                        call[0][0]
                        for call in mock_stderr.write.call_args_list
                        if call[0]
                    ]
                    full_error_output = "".join(error_calls)

                    assert (
                        "Invalid code symbol: 'WrongNamespace.my_theorem'"
                        in full_error_output
                    )
                    assert (
                        "Invalid code symbol: 'MyNamespace.deleted_theorem'"
                        in full_error_output
                    )
                    assert (
                        "Invalid code symbol: 'MyNamespace.my_theorem'"
                        not in full_error_output
                    )
                    assert (
                        "Invalid code symbol: 'unrelated_theorem'"
                        not in full_error_output
                    )


def test_extract_axioms_from_lean_source(tmp_path):
    from verify_metadata import extract_axioms_from_lean_source

    lean_dir = tmp_path / "lean4-proofs"
    lean_dir.mkdir()

    file1 = lean_dir / "TestFile.lean"
    file1.write_text("""
    namespace UALBF.QPN.PrasadSunitha
    /-- Comment containing axiom ignored_in_comment -/
    -- axiom line_comment_ignored
    axiom qpn_div_5_coprime_3_omega_bound {N : ℕ} : True
    end UALBF.QPN.PrasadSunitha
    """)

    axioms = extract_axioms_from_lean_source(str(lean_dir))
    axiom_names = [a["name"] for a in axioms]

    assert "UALBF.QPN.PrasadSunitha.qpn_div_5_coprime_3_omega_bound" in axiom_names
    assert "ignored_in_comment" not in axiom_names
    assert "line_comment_ignored" not in axiom_names


def test_validate_axiomatic_bounds_manifest_detection(tmp_path):
    from verify_metadata import validate_axiomatic_bounds_manifest

    project_dir = tmp_path / "project"
    project_dir.mkdir()
    lean_dir = project_dir / "lean4-proofs"
    lean_dir.mkdir()

    file1 = lean_dir / "PrasadSunitha.lean"
    file1.write_text("""
    namespace UALBF.QPN.PrasadSunitha
    axiom qpn_div_5_coprime_3_omega_bound {N : ℕ} : True
    end UALBF.QPN.PrasadSunitha
    """)

    # Case 1: is_axiomatic is false -> must return 1 error
    bounds_false = {
        "omega_bounds": {"div_5_coprime_3": {"proof_bound": 11, "is_axiomatic": False}}
    }
    errors_false = validate_axiomatic_bounds_manifest(str(project_dir), bounds_false)
    assert errors_false == 1

    # Case 2: is_axiomatic is true -> must return 0 errors
    bounds_true = {
        "omega_bounds": {"div_5_coprime_3": {"proof_bound": 11, "is_axiomatic": True}}
    }
    errors_true = validate_axiomatic_bounds_manifest(str(project_dir), bounds_true)
    assert errors_true == 0


def test_verify_metadata_main():
    verify_metadata_main()


def test_verify_module_readme_references_allows_new_files_and_flags_broken(tmp_path):
    from verify_metadata import verify_module_readme_references

    rust_dir = tmp_path / "rust-engine"
    (rust_dir / "src").mkdir(parents=True)
    (rust_dir / "src" / "main.rs").write_text("fn main() {}\n", encoding="utf-8")
    # Unmentioned new file should NOT cause an error
    (rust_dir / "src" / "brand_new_split.rs").write_text(
        "pub fn helper() {}\n", encoding="utf-8"
    )

    readme = rust_dir / "README.md"
    readme.write_text("- `src/main.rs`\n", encoding="utf-8")
    assert verify_module_readme_references(str(readme), str(rust_dir), (".rs",)) == []

    # Broken reference MUST be reported
    readme.write_text("- `src/main.rs`\n- `src/deleted_module.rs`\n", encoding="utf-8")
    errs = verify_module_readme_references(str(readme), str(rust_dir), (".rs",))
    assert len(errs) == 1
    assert "src/deleted_module.rs" in errs[0]


def test_rust_readme_has_no_duplicate_worker_receipt():
    from pathlib import Path

    rust_readme = Path(__file__).resolve().parent.parent / "rust-engine" / "README.md"
    content = rust_readme.read_text(encoding="utf-8")
    assert content.count("`src/worker_receipt.rs`") == 1


def test_doc_allowlist_json_and_dynamic_derivation(tmp_path):
    import json
    from pathlib import Path
    from verify_metadata import build_dynamic_allowlist, load_static_doc_allowlist

    allowlist_path = Path(__file__).resolve().parent.parent / "doc_allowlist.json"
    raw = json.loads(allowlist_path.read_text(encoding="utf-8"))
    assert isinstance(raw, list) and len(raw) > 0
    assert raw == sorted(raw), "doc_allowlist.json must be sorted"

    loaded = load_static_doc_allowlist(allowlist_path)
    assert "rust" in loaded
    assert "lean" in loaded

    # Dynamic derivation picks up filenames, manifest keys, and Cargo deps
    ualbf_dir = tmp_path / "ualbf-project"
    (ualbf_dir / "rust-engine" / "src").mkdir(parents=True)
    (ualbf_dir / "rust-engine" / "src" / "custom_mod.rs").write_text(
        "", encoding="utf-8"
    )
    (ualbf_dir / "rust-engine" / "Cargo.toml").write_text(
        '[package]\nname = "demo-crate"\n[dependencies]\nmy-cool-dep = "1.0"\n',
        encoding="utf-8",
    )
    (tmp_path / "env_manifest.json").write_text(
        json.dumps({"UALBF_CUSTOM_FLAG": {"status": "active"}}), encoding="utf-8"
    )
    dyn = build_dynamic_allowlist(tmp_path)
    assert "custom_mod.rs" in dyn
    assert "ualbf_custom_flag" in dyn
    assert "my-cool-dep" in dyn
    assert "my_cool_dep" in dyn
    assert "demo-crate" in dyn
