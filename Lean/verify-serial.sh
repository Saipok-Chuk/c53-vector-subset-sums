#!/usr/bin/env bash
# Serial clean local-module verification. Run inside the release directory.
# External dependencies must already be available via Lake (cache get).
set -euo pipefail
cd "$(dirname "$0")"
if [ "${1:-}" != "--inside-lake-env" ]; then
  if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 -c SOURCE-SHA256.txt > serial-source-check.log
  else
    sha256sum -c SOURCE-SHA256.txt > serial-source-check.log
  fi
  echo 'Source checksums: PASS'
  lake --version
  exec lake env bash "$PWD/verify-serial.sh" --inside-lake-env
fi
work=$(mktemp -d "$PWD/.c53-serial.XXXXXX")
out="$work/oleans"
logs="$work/logs"
mkdir -p "$out" "$logs"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
echo "Fresh output directory: $out"
echo "Logs: $logs"
modules=(
  C53
  C53Arithmetic
  C53Project
  C53Reduction
  C53Scalar
  C53Graphs
  C53Stress
  C53Slack
  C53Existence
  C53Target
  C53Calculus
  C53CrossAlgebra
  C53Gram
  C53Alternatives
  C53Tangent
  C53Radial
  C53GraphGeometry
  C53Diagonal
  C53SecondOrder
  C53KKT
  C53StressEnergy
  C53OrderedCurve
  C53RankBridge
  C53GramBridge
  C53KKTGram
  C53MirrorGeometry
  C53GraphArcs
  C53ForkClosure
  C53RadialEndpoint
  C53GraphEndgame
  C53SlackStrict
  C53StressInputs
  C53ActualGram
  C53FeasibleFamily
  C53ForbiddenGraphs
  C53Normalize
  C53Nondegenerate
  C53PlaneRank
  C53FinalBridge
  C53KernelClosure
  C53GraphLift
  C53RadialClosure
  C53UnitSingletons
  C53OrbitReconstruction
  C53CrossRealization
  C53ExactGraphInputs
  C53ActualGraphFrames
  C53SingletonStress
  C53PathOrder
  C53ForkScalarBridge
  C53ForkExclusion
  C53TriangleStress
  C53CrossForward
  C53Extended
  C53Lemma5
  C53Lemma13Order
  C53Lemma13Circle
  C53Lemma13Strict
  C53Lemma13End
  C53Lemma15Stationarity
  C53Lemma15Scalar
  C53Lemma15End
  C53Lemma16Stress
  C53Lemma16End
  C53Lemma17Stress
  C53Lemma17Circle
  C53Lemma17Strict
  C53Lemma17End
  C53Lemma18
  C53Final
)
count=0
for mod in "${modules[@]}"; do
  count=$((count+1))
  printf '[%d/%d] %s ... ' "$count" "${#modules[@]}" "$mod"
  if lean -o "$out/$mod.olean" "$mod.lean" > "$logs/$mod.log" 2>&1; then
    if grep -qE 'sorryAx|declaration uses .sorry.' "$logs/$mod.log"; then
      echo 'AUDIT FAILED'
      grep -nE 'sorryAx|declaration uses .sorry.' "$logs/$mod.log"
      exit 1
    fi
    if [ ! -s "$out/$mod.olean" ]; then
      echo 'Missing olean'; exit 1
    fi
    echo OK
  else
    rc=$?
    echo "FAILED ($rc)"
    tail -60 "$logs/$mod.log"
    echo "Full log: $logs/$mod.log"
    exit "$rc"
  fi
done
if lean C53Audit.lean > "$logs/audit.log" 2>&1; then
  echo 'Lean audit exit code: 0'
else
  rc=$?; echo "Lean audit exit code: $rc"; tail -60 "$logs/audit.log"; exit "$rc"
fi
if grep -n -E 'error:|sorryAx|declaration uses .sorry.' "$logs/audit.log"; then
  echo 'Audit rejected' >&2; exit 1
fi
grep -F "'C53Lemma5.forward' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/audit.log" >/dev/null || { echo "Missing or unexpected audit: C53Lemma5.forward" >&2; exit 1; }
grep -F "'C53Lemma5.converse' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/audit.log" >/dev/null || { echo "Missing or unexpected audit: C53Lemma5.converse" >&2; exit 1; }
grep -F "'C53RadialClosure.scalar_saturation' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/audit.log" >/dev/null || { echo "Missing or unexpected audit: C53RadialClosure.scalar_saturation" >&2; exit 1; }
grep -F "'C53Diagonal.comparison_from_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/audit.log" >/dev/null || { echo "Missing or unexpected audit: C53Diagonal.comparison_from_scalar" >&2; exit 1; }
grep -F "'C53OrbitReconstruction.reconstruct_Y' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/audit.log" >/dev/null || { echo "Missing or unexpected audit: C53OrbitReconstruction.reconstruct_Y" >&2; exit 1; }
grep -F "'C53Calculus.unique_scalar_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/audit.log" >/dev/null || { echo "Missing or unexpected audit: C53Calculus.unique_scalar_maximum" >&2; exit 1; }
grep -F "'C53GraphLift.classify_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/audit.log" >/dev/null || { echo "Missing or unexpected audit: C53GraphLift.classify_maximum" >&2; exit 1; }
grep -F "'C53Lemma13End.exclude_path' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/audit.log" >/dev/null || { echo "Missing or unexpected audit: C53Lemma13End.exclude_path" >&2; exit 1; }
grep -F "'C53ForkExclusion.exclude_fork' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/audit.log" >/dev/null || { echo "Missing or unexpected audit: C53ForkExclusion.exclude_fork" >&2; exit 1; }
grep -F "'C53Lemma15End.exclude_leaves' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/audit.log" >/dev/null || { echo "Missing or unexpected audit: C53Lemma15End.exclude_leaves" >&2; exit 1; }
grep -F "'C53Lemma16End.exclude_tail' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/audit.log" >/dev/null || { echo "Missing or unexpected audit: C53Lemma16End.exclude_tail" >&2; exit 1; }
grep -F "'C53Lemma17End.exclude_bull' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/audit.log" >/dev/null || { echo "Missing or unexpected audit: C53Lemma17End.exclude_bull" >&2; exit 1; }
grep -F "'C53Lemma18.global_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/audit.log" >/dev/null || { echo "Missing or unexpected audit: C53Lemma18.global_coverage" >&2; exit 1; }
grep -F "'C53Final.theorem1' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/audit.log" >/dev/null || { echo "Missing or unexpected audit: C53Final.theorem1" >&2; exit 1; }
grep -F "'C53Final.global_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/audit.log" >/dev/null || { echo "Missing or unexpected audit: C53Final.global_orbit" >&2; exit 1; }
grep -F "'C53Final.theorem2' depends on axioms: [propext, Classical.choice, Quot.sound]" "$logs/audit.log" >/dev/null || { echo "Missing or unexpected audit: C53Final.theorem2" >&2; exit 1; }
grep -F 'depends on axioms:' "$logs/audit.log"
echo 'C53 serial verification: PASS'
