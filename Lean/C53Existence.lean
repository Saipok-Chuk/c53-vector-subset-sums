import C53Reduction
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

/-! The compactness and maximum-attainment component of Lemma 1.
We also instantiate the vector problem in the actual Euclidean 3-space. -/
open scoped BigOperators
noncomputable section
namespace C53Existence
open C53Reduction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem subsetSum_continuous (s : Finset (Fin 5)) :
    Continuous (fun v : Tuple E => subsetSum v s) := by
  unfold subsetSum
  fun_prop

theorem lengthSum_continuous : Continuous (lengthSum : Tuple E → ℝ) := by
  unfold lengthSum
  fun_prop

theorem fullBody_closed : IsClosed (fullBody : Set (Tuple E)) := by
  have he : (fullBody : Set (Tuple E)) =
      ⋂ s : Finset (Fin 5), {v : Tuple E | ‖subsetSum v s‖ ≤ 1} := by
    ext v
    simp [fullBody]
  rw [he]
  exact isClosed_iInter (fun s => isClosed_le (subsetSum_continuous s).norm continuous_const)

theorem fullBody_compact [ProperSpace (Tuple E)] : IsCompact (fullBody : Set (Tuple E)) := by
  apply (isCompact_closedBall (0 : Tuple E) 1).of_isClosed_subset fullBody_closed
  intro v hv
  have h : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2
    (fun i => by simpa [subsetSum] using hv ({i} : Finset (Fin 5)))
  simpa [Metric.mem_closedBall, dist_zero_right] using h

theorem fullBody_nonempty : (fullBody : Set (Tuple E)).Nonempty := by
  refine ⟨0, ?_⟩
  intro s
  simp [subsetSum]

theorem exists_full_maximum [ProperSpace (Tuple E)] :
    ∃ v : Tuple E, C53.maximizes lengthSum fullBody v := by
  obtain ⟨v,hv,hm⟩ := (fullBody_compact (E := E)).exists_isMaxOn
    (fullBody_nonempty (E := E)) (lengthSum_continuous (E := E)).continuousOn
  exact ⟨v,hv,hm⟩

abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem exists_zero_maximum_R3 :
    ∃ v : Tuple E3, C53.maximizes lengthSum zeroBody v := by
  obtain ⟨v,hv⟩ := exists_full_maximum (E := E3)
  exact ⟨v,full_maximum_in_zero_body v hv⟩

#print axioms fullBody_compact
#print axioms exists_zero_maximum_R3

end C53Existence
