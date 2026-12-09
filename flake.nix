{
  description = "UALBF Nix-Based Reproducibility Suite";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { self, nixpkgs, flake-utils }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = import nixpkgs {
          inherit system;
          config = {
            allowDeprecatedx86_64Darwin = "force";
          };
        };

        rustToolchain = let
          systemMap = {
            "x86_64-linux" = {
              url = "https://static.rust-lang.org/dist/rust-1.96.0-x86_64-unknown-linux-gnu.tar.xz";
              sha256 = "c295047583a56238ea06b43f849f4b877fa12bfd4c7103f8d9a74c94c9c4e108";
            };
            "x86_64-darwin" = {
              url = "https://static.rust-lang.org/dist/rust-1.96.0-x86_64-apple-darwin.tar.xz";
              sha256 = "63a6d717a5e5392ac43f0a1593e7aabe6128c8685d318cb890603b1688cb3339";
            };
            "aarch64-darwin" = {
              url = "https://static.rust-lang.org/dist/rust-1.96.0-aarch64-apple-darwin.tar.xz";
              sha256 = "f04a974f3579d3524f6b9bc6490a27c9fb358050e7cd8a641945f30bf24c1dce";
            };
          };
          systemInfo = systemMap.${system} or systemMap."x86_64-linux";
        in pkgs.stdenv.mkDerivation {
          pname = "rust-toolchain";
          version = "1.96.0";
          src = pkgs.fetchurl {
            url = systemInfo.url;
            sha256 = systemInfo.sha256;
          };
          nativeBuildInputs = pkgs.lib.optional pkgs.stdenv.isLinux pkgs.autoPatchelfHook;
          buildInputs = pkgs.lib.optionals pkgs.stdenv.isLinux [
            pkgs.zlib
            pkgs.curl
            pkgs.openssl
            pkgs.stdenv.cc.cc.lib
          ];
          dontStrip = true;
          installPhase = ''
            patchShebangs .
            ./install.sh --prefix=$out --disable-ldconfig
          '';
        };

        rustPlatform = pkgs.makeRustPlatform {
          cargo = rustToolchain;
          rustc = rustToolchain;
        };

        lakeManifest = builtins.fromJSON (builtins.readFile ./ualbf-project/lean4-proofs/lake-manifest.json);
        
        linkPackages = pkgs.lib.concatStringsSep "\n" (map (pkg: ''
          mkdir -p .lake/packages/${pkg.name}
          cp -rT ${builtins.fetchGit { url = pkg.url; rev = pkg.rev; submodules = true; }} .lake/packages/${pkg.name}
          chmod -R +w .lake/packages/${pkg.name}
        '') lakeManifest.packages);

        rewriteManifest = ''
          jq '
            .packages |= map(
              if .type == "git" then
                .type = "path" | .dir = ".lake/packages/" + .name
              else . end
            )
          ' lake-manifest.json > lake-manifest.json.tmp
          mv lake-manifest.json.tmp lake-manifest.json
          sed -i 's/from git ".*"/from ".lake\/packages\/mathlib"/g' lakefile.lean
        '';

        leanDeps = pkgs.stdenv.mkDerivation {
          pname = "lean-deps";
          version = "0.1.0";
          src = pkgs.lib.cleanSourceWith {
            src = ./ualbf-project/lean4-proofs;
            filter = path: type: builtins.match ".*(lake-manifest.json|lakefile.lean|lean-toolchain|lakefile.toml|.*\\.h)$" path != null || type == "directory";
          };
          nativeBuildInputs = [ pkgs.lean4 pkgs.git pkgs.cacert pkgs.jq pkgs.curl ];
          buildPhase = ''
            export HOME=$TMPDIR
            export GIT_SSL_CAINFO="${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt"
            export SSL_CERT_FILE="${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt"
            ${linkPackages}
            ${rewriteManifest}
            if grep -q "mathlib" lake-manifest.json; then
              lake exe cache get || true
            fi
            # We specifically build proofwidgets to fetch the JS assets
            export PROOFWIDGETS_ALLOW_NET=1
            bash ${./ualbf-project/scripts/fetch_proofwidgets_assets.sh} lake-manifest.json
            lake build proofwidgets
            lake build LeanSearchClient || true
            # Clean up locally compiled files that contain the FOD store path to maintain hash reproducibility
            echo "Cleaning up compiled files to prevent store path leaks..."
            # Delete all compiled files except those in mathlib (which are from cache and safe)
            find .lake -type f \( -name '*.olean' -o -name '*.ilean' -o -name '*.c' -o -name '*.o' \) | grep -v "\.lake/packages/mathlib" | xargs rm -f || true
            # Keep ProofWidgets' widget build traces: without them lake re-runs
            # `npm install` downstream (no npm in the sandbox) and ProofWidgets'
            # errorOnBuild guard rejects rebuilding the vendored JS bundle.
            find .lake -type f -name '*.trace*' -not -path '*/proofwidgets/widget/*' -delete || true
            find .lake -type f -name '*.hash' -not -path '*/proofwidgets/widget/*' -delete || true
            find .lake -type f -name '*.setup.json' -delete || true
            find .lake -name 'lake-manifest.json.tmp' -delete || true


            # Clean up compiled files to avoid hash non-determinism?
            # Actually, `lake exe cache get` creates .olean files. Let's keep them so the main build is fast.

          '';
          installPhase = ''
            # Remove any binaries built which might contain nix store paths
            find .lake -type f -name cache.rsp -delete || true
            find .lake -type f -name cache -delete || true
            rm -rf .lake/packages/mathlib/.lake/build/bin || true
            mkdir -p $out
            cp -r .lake $out/
          '';
          dontFixup = true;
          outputHashAlgo = "sha256";
          outputHashMode = "recursive";
          outputHash = "sha256-fPol3uoBBgJ0Z+DA7oQwxQOjvbQ2yjSYBayp08xYDXQ=";
        };

        leanPkg = pkgs.stdenv.mkDerivation {
          pname = "ualbf-lean4-proofs";
          version = "0.1.0";
          src = ./ualbf-project/lean4-proofs;

          nativeBuildInputs = [ pkgs.lean4 pkgs.git pkgs.cacert pkgs.jq ];

          preBuild = ''
            chmod +w ..
            mkdir -p ../verification-lib/include ../target/include ../verification-lib/target/release ../target/release ../target/debug

            shopt -s nullglob
            libs=(${verificationLib}/lib/libverification_lib.*)
            shopt -u nullglob
            if [ "''${#libs[@]}" -eq 0 ]; then
              echo "Error: no libverification_lib.* artifacts found in ${verificationLib}/lib" >&2
              exit 1
            fi
            for lib in "''${libs[@]}"; do
              ln -sf "$lib" ../verification-lib/target/release/
              ln -sf "$lib" ../target/release/
            done

            header="${verificationLib}/include/verification_ffi.h"
            if [ ! -f "$header" ]; then
              echo "Error: required header not found: $header" >&2
              exit 1
            fi
            cp -f "$header" ../verification-lib/include/
            cp -f "$header" ../target/include/
            export CPATH="../verification-lib/include:../target/include:$CPATH"
          '';

          buildPhase = ''
            export HOME=$TMPDIR
            export GIT_SSL_CAINFO="${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt"
            export SSL_CERT_FILE="${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt"
            cp -r ${leanDeps}/.lake .lake
            chmod -R +w .lake
            ${rewriteManifest}
            lake build -Kwarnings_as_errors UALBF
            lake build -Kwarnings_as_errors
          '';

          installPhase = ''
            mkdir -p $out
            cp -r .lake $out/
          '';
        };


        verificationLib = rustPlatform.buildRustPackage {
          pname = "verification-lib";
          version = "0.1.0";
          src = pkgs.lib.cleanSourceWith {
            src = ./.;
            filter = path: type:
              let 
                p = toString path;
              in
                builtins.match ".*(Cargo\\.toml|Cargo\\.lock|verification-lib.*|rust-engine.*|bounds_manifest\\.json|proof_manifest\\.json|schema_manifest\\.json|env_manifest.*|docs_manifest.*)$" p != null || type == "directory";
          };
          sourceRoot = "source/ualbf-project";
          buildAndTestSubdir = "verification-lib";

          cargoBuildFlags = [ "-p" "verification-lib" ];
          cargoTestFlags = [ "-p" "verification-lib" ];

          cargoLock = {
            lockFile = ./ualbf-project/Cargo.lock;
          };

          nativeBuildInputs = [
            pkgs.python3
            pkgs.pkg-config
            pkgs.llvmPackages.libclang
          ];

          buildInputs = [
            pkgs.z3
            pkgs.z3.dev
            pkgs.libcxx
          ] ++ pkgs.lib.optionals (!pkgs.stdenv.isDarwin) [
            pkgs.pkgsStatic.gmp
            pkgs.pkgsStatic.libuv
            pkgs.ocl-icd
            pkgs.opencl-headers
          ] ++ pkgs.lib.optionals pkgs.stdenv.isDarwin [
            pkgs.gmp
            pkgs.libuv
          ];

          buildFeatures = [ "python" "signing" ];
          
          preBuild = ''
            chmod +w ..
            chmod -R +w . || true
            find . -maxdepth 2 -name Cargo.toml -exec sed -i 's/crate-type = .*/crate-type = \["staticlib", "cdylib", "rlib"\]/g' {} +
            export LIBCLANG_PATH="${pkgs.llvmPackages.libclang.lib}/lib"
            export Z3_SYS_Z3_HEADER="${pkgs.z3.dev}/include/z3.h"
            export Z3_LIBRARY_PATH_OVERRIDE="${pkgs.z3}/lib"
          '';

          installPhase = ''
            mkdir -p $out/lib $out/include

            lib_found=0
            for search_dir in target ../target; do
              if [ -d "$search_dir" ]; then
                while IFS= read -r -d "" f; do
                  cp -f "$f" "$out/lib/"
                  lib_found=1
                done < <(find "$search_dir" -not -type d -name "libverification_lib.*" -print0)
              fi
            done
            if [ "$lib_found" -eq 0 ]; then
              echo "Error: no libverification_lib.* artifacts found in target or ../target" >&2
              exit 1
            fi

            header_found=0
            for search_dir in . ../target; do
              if [ -d "$search_dir" ]; then
                while IFS= read -r -d "" f; do
                  cp -f "$f" "$out/include/"
                  header_found=1
                done < <(find "$search_dir" -not -type d -name "verification_ffi.h" -print0)
              fi
            done
            if [ "$header_found" -eq 0 ] || [ ! -f "$out/include/verification_ffi.h" ]; then
              echo "Error: verification_ffi.h not found in . or ../target" >&2
              exit 1
            fi
          '';
        };

        ualbfEngine = rustPlatform.buildRustPackage {
          pname = "ualbf-engine";
          version = "0.1.0";
          src = pkgs.lib.cleanSourceWith {
            src = ./.;
            filter = path: type:
              let 
                p = toString path;
              in
                builtins.match ".*(Cargo\\.toml|Cargo\\.lock|rust-engine.*|verification-lib.*|scripts.*|bounds_manifest\\.json|proof_manifest\\.json|schema_manifest\\.json|env_manifest.*|docs_manifest.*|lean4-proofs.*)$" p != null || type == "directory";
          };

          sourceRoot = "source/ualbf-project/rust-engine";

          cargoLock = {
            lockFile = ./ualbf-project/Cargo.lock;
          };

          nativeBuildInputs = [
            pkgs.pkg-config
            pkgs.lean4
            pkgs.llvmPackages.libclang
            pkgs.m4
          ];

          buildInputs = [
            pkgs.z3
            pkgs.libcxx
          ] ++ pkgs.lib.optionals (!pkgs.stdenv.isDarwin) [
            pkgs.pkgsStatic.gmp
            pkgs.pkgsStatic.libuv
            pkgs.ocl-icd
            pkgs.opencl-headers
          ] ++ pkgs.lib.optionals pkgs.stdenv.isDarwin [
            pkgs.gmp
            pkgs.libuv
          ];

          # Symlink the built Lean objects so build.rs can find them.
          preBuild = ''
            chmod +w ..
            mkdir -p ../lean4-proofs
            chmod -R +w ../lean4-proofs || true
            ln -s ${leanPkg}/.lake ../lean4-proofs/.lake
            export LEAN_SYSROOT="${pkgs.lean4}"
            export LIBCLANG_PATH="${pkgs.llvmPackages.libclang.lib}/lib"
            # Explicitly export Z3_SYS_Z3_HEADER so z3-sys instantly finds the precompiled system Z3 headers
            # from the Nix store rather than compiling Z3 from source.
            # We use pkgs.z3.dev because Nixpkgs splits z3 into multiple outputs (out and dev),
            # and z3.h is packaged only under the dev output path.
            # This avoids compilation failures during the Build and Verify phase.
            export Z3_SYS_Z3_HEADER="${pkgs.z3.dev}/include/z3.h"
            # Explicitly export Z3_LIBRARY_PATH_OVERRIDE so z3-sys links against precompiled libz3 library files
            # from the Nix store rather than downloading/compiling Z3 from source.
            export Z3_LIBRARY_PATH_OVERRIDE="${pkgs.z3}/lib"
          '';
        };

        siteSrc = pkgs.lib.cleanSourceWith {
          src = ./site;
          filter = path: type:
            let
              base = baseNameOf path;
            in
              !(builtins.elem base [ "node_modules" "dist" ".astro" ]);
        };

        siteAuditSrc = pkgs.lib.cleanSourceWith {
          src = ./site-audit;
          filter = path: type:
            let
              base = baseNameOf path;
            in
              !(builtins.elem base [ "node_modules" "reports" ]);
        };

        leanProofSources = pkgs.lib.cleanSourceWith {
          src = ./ualbf-project/lean4-proofs;
          filter = path: type:
            let
              base = baseNameOf path;
            in
              base != ".lake" && (type == "directory" || pkgs.lib.hasSuffix ".lean" (toString path));
        };

        siteNpmDepsHash = "sha256-XKrPh47pqxhViHe5jYvpK7kEkIsTWOjPbCOVSICUIt4=";

        sitePkg = pkgs.buildNpmPackage {
          pname = "ualbf-quasiperfect-site";
          version = "1.0.0";
          src = siteSrc;

          npmDepsHash = siteNpmDepsHash;

          ASTRO_TELEMETRY_DISABLED = "1";
          UALBF_PROOF_MANIFEST_PATH = ./ualbf-project/proof_manifest.json;
          UALBF_BOUNDS_MANIFEST_PATH = ./ualbf-project/bounds_manifest.json;
          UALBF_LEAN_PROOFS_DIR = leanProofSources;

          doCheck = true;
          checkPhase = ''
            runHook preCheck
            npm run check
            runHook postCheck
          '';

          installPhase = ''
            runHook preInstall
            mkdir -p $out
            cp -r dist/. $out/
            runHook postInstall
          '';
        };

        frontendStaticCheck = pkgs.buildNpmPackage {
          pname = "frontend-static-check";
          version = "1.0.0";
          src = siteSrc;

          npmDepsHash = siteNpmDepsHash;
          dontNpmBuild = true;

          ASTRO_TELEMETRY_DISABLED = "1";

          nativeBuildInputs = [
            pkgs.biome
            pkgs.typescript
          ];

          buildPhase = ''
            runHook preBuild
            echo "Running Biome formatting and linting checks on site/..."
            biome check .
            echo "Running Biome formatting and linting checks on site-audit/..."
            mkdir -p "$TMPDIR/biome-workspace/site" "$TMPDIR/biome-workspace/site-audit"
            cp biome.json "$TMPDIR/biome-workspace/site/biome.json"
            cp -r ${siteAuditSrc}/. "$TMPDIR/biome-workspace/site-audit/"
            chmod -R u+w "$TMPDIR/biome-workspace/site-audit"
            (cd "$TMPDIR/biome-workspace/site-audit" && biome check .)
            echo "Running Astro template and TypeScript strict typecheck..."
            npm run typecheck
            echo "Running reduced-motion CSS and static asset budget checks..."
            SITE_DIST_DIR="${sitePkg}" node scripts/check-frontend-static.mjs
            runHook postBuild
          '';

          installPhase = ''
            runHook preInstall
            mkdir -p $out
            touch $out/success
            runHook postInstall
          '';
        };

      in
      {
        packages = {
          default = ualbfEngine;
          engine = ualbfEngine;
          leanDeps = leanDeps;
          lean = leanPkg;
          site = sitePkg;
        };

        checks = {
          rust-literals = pkgs.stdenv.mkDerivation {
            pname = "rust-literals-check";
            version = "0.1.0";
            src = pkgs.lib.cleanSourceWith {
              src = ./.;
              filter = path: type:
                let 
                  p = toString path;
                in
                  builtins.match ".*(ualbf-project.*|env_manifest\\.json|env_manifest\\.schema\\.json|docs_manifest\\.json)$" p != null || type == "directory";
            };

            sourceRoot = "source/ualbf-project";

            nativeBuildInputs = [ pkgs.python3 ];

            buildPhase = ''
              echo "Running Rust literal validation..."
              python3 scripts/check_literals.py
            '';

            installPhase = ''
              mkdir -p $out
              touch $out/success
            '';
          };

          latex-paper = pkgs.stdenv.mkDerivation {
            pname = "latex-paper-check";
            version = "0.1.0";
            src = pkgs.lib.cleanSourceWith {
              src = ./.;
              filter = path: type:
                let 
                  p = toString path;
                in
                  builtins.match ".*(paper.*|rust-engine.*|verification-lib.*|scripts.*|bounds_manifest\\.json|proof_manifest\\.json|schema_manifest\\.json|env_manifest.*|docs_manifest.*|.*\\.py|.*\\.json)$" p != null || type == "directory";
            };
            sourceRoot = "source/ualbf-project";

            nativeBuildInputs = [ 
              pkgs.python3 
              pkgs.python3Packages.pygments 
              pkgs.python3Packages.cryptography
              (if pkgs ? texliveFull then pkgs.texliveFull else pkgs.texlive.combined.scheme-full)
              pkgs.gnumake 
              pkgs.which
            ];

            buildPhase = ''
              export HOME=$TMPDIR
              echo "Setting up verification-lib..."
              cp ${verificationLib}/lib/libverification_lib.so ./verification_lib.so || cp ${verificationLib}/lib/libverification_lib.dylib ./verification_lib.so || cp ${verificationLib}/lib/libverification_lib.* ./verification_lib.so
              
              echo "Patching argparse for latexminted..."
              cp $(python3 -c "import argparse; print(argparse.__file__)") paper/argparse.py
              sed -i 's/parser = self._parser_class(\*\*kwargs)/kwargs.pop("color", None); parser = self._parser_class(\*\*kwargs)/g' paper/argparse.py
              export PYTHONPATH=$PWD:$PWD/paper:$PYTHONPATH

              echo "Generating test certificate..."
              python3 -c '
import json, cert_util
cert, pub_hex = cert_util.create_signed_test_cert("proof_manifest.json", "bounds_manifest.json")
with open("test_cert.json", "w") as f:
    json.dump(cert, f)
with open("pubkey.txt", "w") as f:
    f.write(pub_hex)
'
              export UALBF_CERT_PATH=$PWD/test_cert.json
              export UALBF_TRUSTED_PUBLIC_KEY=$(cat pubkey.txt)
              export PYTHONPATH=$PWD:$PWD/paper:$PYTHONPATH
              
              echo "Compiling LaTeX paper..."
              cd paper
              make all
              cd ..
              cd ..
            '';

            installPhase = ''
              mkdir -p $out
              cp ualbf-project/paper/main.pdf $out/
              touch $out/success
            '';
          };
          formatting = pkgs.stdenv.mkDerivation {
            pname = "lean-formatting-check";
            version = "0.1.0";
            src = ./ualbf-project/lean4-proofs;

            nativeBuildInputs = [ pkgs.bash pkgs.gawk pkgs.diffutils pkgs.coreutils pkgs.findutils ];

            buildPhase = ''
              echo "Checking for trailing whitespace, tabs, and missing newlines..."
              bash ${./ualbf-project/scripts/check_lean_fmt.sh} .
            '';

            installPhase = ''
              mkdir -p $out
              touch $out/success
            '';
          };

          warnings = leanPkg;
          site = sitePkg;
          frontend-static = frontendStaticCheck;
        };

        devShells.default = pkgs.mkShell {
          nativeBuildInputs = [
            pkgs.m4
            pkgs.cargo-llvm-cov
            pkgs.pre-commit
            pkgs.ruff
            pkgs.shellcheck
            pkgs.actionlint
            pkgs.yamllint
            rustToolchain
          ];
          buildInputs = [
            pkgs.lean4
            pkgs.nodejs
            pkgs.biome
            pkgs.typescript
            (pkgs.python3.withPackages (ps: with ps; [
              mypy
              pytest
              pytest-cov
              pytest-mock
              cryptography
            ]))
            pkgs.z3
            pkgs.z3.dev
            pkgs.pkg-config
            pkgs.llvmPackages.libclang
            pkgs.libcxx
          ] ++ pkgs.lib.optionals (!pkgs.stdenv.isDarwin) [
            pkgs.pkgsStatic.gmp
            pkgs.pkgsStatic.libuv
            pkgs.ocl-icd
            pkgs.opencl-headers
          ] ++ pkgs.lib.optionals pkgs.stdenv.isDarwin [
            pkgs.gmp
            pkgs.libuv
          ];

          LEAN_SYSROOT = "${pkgs.lean4}";
          LIBCLANG_PATH = "${pkgs.llvmPackages.libclang.lib}/lib";
          # We use pkgs.z3.dev as Nixpkgs separates development headers from standard package outputs
          Z3_SYS_Z3_HEADER = "${pkgs.z3.dev}/include/z3.h";
          # We use pkgs.z3 to specify precompiled Z3 library files path for z3-sys crate
          Z3_LIBRARY_PATH_OVERRIDE = "${pkgs.z3}/lib";

          shellHook = ''
            export LEAN_SYSROOT="${pkgs.lean4}"
            export LIBCLANG_PATH="${pkgs.llvmPackages.libclang.lib}/lib"
            export Z3_SYS_Z3_HEADER="${pkgs.z3.dev}/include/z3.h"
            export Z3_LIBRARY_PATH_OVERRIDE="${pkgs.z3}/lib"
            export CPATH="$PWD/ualbf-project/verification-lib/include:$PWD/ualbf-project/target/include:$CPATH"
            if [ -z "''${CI:-}" ] && [ -e .git ]; then
              PRE_COMMIT_HOOK="$(git rev-parse --git-path hooks/pre-commit 2>/dev/null || echo .git/hooks/pre-commit)"
              if [ ! -f "$PRE_COMMIT_HOOK" ]; then
                pre-commit install --install-hooks >&2 || true
              fi
              PRE_PUSH_HOOK="$(git rev-parse --git-path hooks/pre-push 2>/dev/null || echo .git/hooks/pre-push)"
              if [ ! -f "$PRE_PUSH_HOOK" ]; then
                pre-commit install --hook-type pre-push --install-hooks >&2 || true
              fi
            fi
          '';
        };

        devShells.frontend = pkgs.mkShell {
          packages = [
            pkgs.nodejs
            pkgs.biome
            pkgs.typescript
          ];
        };
      }
    );
}
