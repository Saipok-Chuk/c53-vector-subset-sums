import C53Extended
import C53Final

/-! Public verification entry point. No new mathematical definitions or assumptions. -/

#check (C53Final.theorem2 : C53Target.FullSharpSpec)
#print C53Target.FullSharpSpec
#print axioms C53Lemma5.forward
#print axioms C53Lemma5.converse
#print axioms C53RadialClosure.scalar_saturation
#print axioms C53Diagonal.comparison_from_scalar
#print axioms C53OrbitReconstruction.reconstruct_Y
#print axioms C53Calculus.unique_scalar_maximum
#print axioms C53GraphLift.classify_maximum
#print axioms C53Lemma13End.exclude_path
#print axioms C53ForkExclusion.exclude_fork
#print axioms C53Lemma15End.exclude_leaves
#print axioms C53Lemma16End.exclude_tail
#print axioms C53Lemma17End.exclude_bull
#print axioms C53Lemma18.global_coverage
#print axioms C53Final.theorem1
#print axioms C53Final.global_orbit
#print axioms C53Final.theorem2
