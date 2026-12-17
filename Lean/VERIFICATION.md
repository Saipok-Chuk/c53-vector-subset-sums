# Verification record

## Reported local tests

On 17 December 2026 the project owner reported exit code 0 for the final module and later `C53 serial verification: PASS` in a fresh project directory on macOS (Lean 4.37.0). The serial script compiled all 70 original modules into a fresh output directory and checked all 16 required audit lines. This describes what the script tests and the reported result; it is not a claim of a separate run by the packaging environment.

The uploaded release snapshot omitted log files and `.olean` files. Earlier local logs are retained from `C53-Verified-Source.zip` in `evidence/`. The reported serial excerpt is recorded separately and is not a substitute for the complete serial log. For archival completeness, retain the original serial audit log on the verifying machine.

## Packaging checks

All 71 Lean files (including `C53Audit.lean`), the dependency manifest, the toolchain file and the serial script match the uploaded verified release byte-for-byte. All 70 original Lean files match the earlier source archive. The source checksum list passes. No build outputs or transient directories are shipped. The only default verification change is the wrapper `verify.sh`, which invokes the unchanged serial script. The older Lake script is retained as a historical text file, not recommended for execution.

## Limitations

The native Lake batch build failed with a stack overflow (`Abort trap: 6`, exit code 134) in the user's reproduction attempt. The serial route passed according to the user's report. The underlying Lake issue remains unresolved. Neither this package's static checks nor the Lean proof imply independent verification of every natural-language claim in the manuscript. See `PROOF-ALIGNMENT.md`.
