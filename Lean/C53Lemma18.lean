import C53GraphLift
import C53Lemma13End
import C53ForkExclusion
import C53Lemma15End
import C53Lemma16End
import C53Lemma17End

/-! Manuscript Lemma 18: unconditional global coverage.
All five exact graph exclusions are supplied by their actual proofs.
No geometric exclusion is retained as a hypothesis. -/
noncomputable section
namespace C53Lemma18
open C53Reduction C53Existence C53GraphLift

/-- Every global maximizer on the zero-sum body belongs to the cross locus X. -/
theorem global_coverage (v : Tuple E3)
    (hm : C53.maximizes lengthSum zeroBody v) :
    v ∈ CrossLocus :=
  global_coverage_of_five
    C53Lemma13End.exclude_path
    C53ForkExclusion.exclude_fork
    C53Lemma15End.exclude_leaves
    C53Lemma17End.exclude_bull
    C53Lemma16End.exclude_tail
    v hm

/-- On X, global maximality and maximality restricted to X agree.
This is a consequence of coverage and attainment, not an extra premise. -/
theorem maximum_iff_cross_maximum (v : Tuple E3) :
    C53.maximizes lengthSum zeroBody v ↔
    C53.maximizes lengthSum CrossLocus v := by
  constructor
  · intro hm
    refine ⟨global_coverage v hm, ?_⟩
    intro w hw
    exact hm.2 w hw.1
  · intro hm
    obtain ⟨u, hu⟩ := exists_zero_maximum_R3
    refine ⟨hm.1.1, ?_⟩
    intro w hw
    exact (hu.2 w hw).trans (hm.2 u (global_coverage u hu))

-- Audit the entire coverage chain in one compile.
#print axioms C53GraphLift.classify_maximum
#print axioms C53GraphLift.global_coverage_of_five
#print axioms C53Lemma13End.exclude_path
#print axioms C53ForkExclusion.exclude_fork
#print axioms C53Lemma15End.exclude_leaves
#print axioms C53Lemma16End.exclude_tail
#print axioms C53Lemma17End.exclude_bull
#print axioms global_coverage
#print axioms maximum_iff_cross_maximum
end C53Lemma18
