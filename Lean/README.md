# C53 — Largest Subset Sums of Five Vectors in Three Dimensions

Lean 4 formalization of the exact minimum of the largest subset-sum norm of five vectors in three-dimensional Euclidean space, including the unique optimal scalar parameter and the complete minimizing orbit.

## Main result

For five vectors $v_i$ in $\mathbb R^3$, define $\Phi(v)=\sum_i\|v_i\|$ and $P(v)=\max_{I\subseteq\{0,1,2,3,4\}}\|\sum_{i\in I}v_i\|$. The minimization domain is $\Phi(v)=1$, without zero-sum or nondegeneracy assumptions. Define

$$f(r)=\frac{(1-r)(3-2r)}{3+r},\qquad \Psi(r)=1+2\sqrt r+\sqrt{1-r}+\sqrt{f(r)}.$$

There is a unique maximizer $r^\dagger\in(2/5,1/2)$ of $\Psi$ on $[0,1]$. The sharp minimum is $1/\Psi(r^\dagger)$, and the minimizing tuples are exactly the scaled common orthogonal images and permutations of the explicit coordinate family `C53Target.U r`. See `C53Target.lean` for the full quantified specification and coordinates.

```lean
import C53Final

#check (C53Final.theorem2 : C53Target.FullSharpSpec)
#print axioms C53Final.theorem1
#print axioms C53Final.theorem2
```

The reported axiom dependencies of both final theorems are exactly `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduce the proof

Prerequisites: Elan, Git, Bash, a SHA-256 utility (`shasum` or `sha256sum`), network access to pinned dependencies and Mathlib caches, and sufficient disk space. Lean and Mathlib are pinned to v4.37.0; exact dependency commits are in `lake-manifest.json`.

In a fresh checkout or extracted directory, run:

```sh
lake exe cache get C53Audit.lean
bash verify-serial.sh
```

`bash verify.sh` is an equivalent convenience entry point. The serial script checks the 70 original Lean files against `SOURCE-SHA256.txt`, compiles every one in dependency order into a new `.c53-serial.*` directory, and runs `C53Audit.lean`. It requires 16 named declarations to have the expected axiom dependencies. No project `.olean` files are distributed. The fresh directory is important: do not reuse old project build outputs for an independent reproduction. Full per-module logs and the final audit are saved in the printed work directory.

Success ends with:

```text
Lean audit exit code: 0
...
C53 serial verification: PASS
```

**Known limitation:** the conventional `lake build C53Extended` route aborted with a stack overflow and unusually large repeated import-warning output in the reported macOS test. Its underlying cause has not been resolved. Use the serial route above, not the historical Lake build script. No mathematical proof changes were needed for the successful serial run.

## Verification record

- 70 original Lean files, 19,818 lines, plus the audit entry point.
- All 70 originals are byte-identical to the earlier locally verified source archive.
- The project owner reported successful full serial verification in a fresh macOS project directory on 17 December 2026, using Lean 4.37.0.
- `evidence/` preserves the earlier local compiler logs and the reported serial output excerpt; the full fresh-run log was not included in the uploaded archive.
- The packaging environment did not independently execute Lean or Lake. See `VERIFICATION.md` for evidence boundaries.

## Proof map

| Manuscript | Lean entry point |
|---|---|
| Lemmas 1–4 | `C53Reduction`, `C53Normalize`, `C53OrbitReconstruction`, `C53Calculus` |
| Lemmas 5–7 | `C53Lemma5`, `C53RadialClosure`, `C53Diagonal` |
| Lemmas 8–12 | `C53FeasibleFamily`, `C53KernelClosure`, `C53GraphLift` and supporting modules |
| Lemma 13 — path | `C53Lemma13End.exclude_path` |
| Lemma 14 — fork | `C53ForkExclusion.exclude_fork` |
| Lemma 15 — two leaves | `C53Lemma15End.exclude_leaves` |
| Lemma 16 — tail | `C53Lemma16End.exclude_tail` |
| Lemma 17 — bull | `C53Lemma17End.exclude_bull` |
| Lemma 18 | `C53Lemma18.global_coverage` |
| Theorem 1 | `C53Final.theorem1` |
| Theorem 2 | `C53Final.theorem2` |

`PROOF-ALIGNMENT.md` contains the detailed manuscript mapping and qualifications. In particular the formal proof establishes the unconditional sharp-value and equality-orbit specification, not a literal translation of every auxiliary statement at its most general quantifier scope. Theorem 1 uses global coverage for existence; some auxiliary lemmas use global rather than local maximality. The separate zero-sum, nonzero-entry and spanning corollaries have not all been presented as standalone audited declarations. Literature priority is not established by formal verification.

## Provenance and publication

The manuscript describes AI-generated research development and proof from the outset; this formalization was likewise developed with AI assistance and tested locally by the project owner. This package does not assign authorship, a license, or publication permission. Confirm the intended attribution and license before making the repository public. No manuscript PDF is bundled; add the intended version separately if authorized.
