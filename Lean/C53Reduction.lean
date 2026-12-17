import C53
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! The strict zero-sum reduction of Lemma 1, for five actual vectors in
any real inner product space. The objective uses the total length, with
all 32 subset bounds. No geometric optimization hypotheses are assumed. -/

open scoped BigOperators

noncomputable section

namespace C53Reduction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Tuple (E : Type*) := Fin 5 → E

def total (v : Tuple E) : E := ∑ i, v i

def lengthSum (v : Tuple E) : ℝ := ∑ i, ‖v i‖

def subsetSum (v : Tuple E) (s : Finset (Fin 5)) : E := ∑ i ∈ s, v i

def fullBody : Set (Tuple E) := {v | ∀ s : Finset (Fin 5), ‖subsetSum v s‖ ≤ 1}

def zeroBody : Set (Tuple E) :=
  {v | total v = 0 ∧ (∀ i, ‖v i‖ ≤ 1) ∧ (∀ i j, i ≠ j → ‖v i + v j‖ ≤ 1)}

def replace (v : Tuple E) (j : Fin 5) : Tuple E :=
  fun i => v i - if i = j then total v else 0

theorem subset_complement (v : Tuple E) (s : Finset (Fin 5)) :
    subsetSum v sᶜ + subsetSum v s = total v := by
  simpa [subsetSum, total] using (Finset.sum_compl_add_sum s v)

theorem replacement_subset (v : Tuple E) (j : Fin 5) (s : Finset (Fin 5)) :
    subsetSum (replace v j) s = subsetSum v s - (if j ∈ s then total v else 0) := by
  unfold subsetSum replace
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']

theorem replacement_zero (v : Tuple E) (j : Fin 5) : total (replace v j) = 0 := by
  change subsetSum (replace v j) Finset.univ = 0
  rw [replacement_subset]
  simp [subsetSum, total]

theorem replacement_feasible (v : Tuple E) (j : Fin 5) (hv : v ∈ fullBody) :
    replace v j ∈ fullBody := by
  intro s
  rw [replacement_subset]
  by_cases hj : j ∈ s
  · rw [if_pos hj]
    have he : subsetSum v s - total v = -subsetSum v sᶜ := by
      rw [← subset_complement v s]
      abel
    rw [he, norm_neg]
    exact hv sᶜ
  · rw [if_neg hj, sub_zero]
    exact hv s

theorem exists_small_inner (v : Tuple E) :
    ∃ j : Fin 5, 5 * inner ℝ (v j) (total v) ≤ ‖total v‖^2 := by
  by_contra! h
  have hs : (∑ i : Fin 5, inner ℝ (v i) (total v)) = ‖total v‖^2 := by
    rw [← sum_inner]
    exact real_inner_self_eq_norm_sq (total v)
  have hh := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin 5)))
    (f := fun _ => ‖total v‖^2) (g := fun i => 5 * inner ℝ (v i) (total v))
    (fun i _ => (h i).le) ⟨0, Finset.mem_univ _, h 0⟩
  rw [← Finset.mul_sum, hs] at hh
  norm_num [Finset.sum_const, nsmul_eq_mul] at hh <;> linarith

theorem replacement_strict_growth (v : Tuple E) (ht : total v ≠ 0) :
    ∃ j : Fin 5, lengthSum v < lengthSum (replace v j) := by
  obtain ⟨j, hj⟩ := exists_small_inner v
  have hp : 0 < ‖total v‖ := norm_pos_iff.mpr ht
  have hsq : ‖v j‖^2 < ‖v j - total v‖^2 := by
    rw [norm_sub_sq_real]
    nlinarith only [hj, sq_pos_of_pos hp]
  have hlen : ‖v j‖ < ‖v j - total v‖ := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg (norm_nonneg (v j)) (norm_nonneg (v j - total v)))
    nlinarith only [hprod, hsq]
  refine ⟨j, ?_⟩
  unfold lengthSum
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : i = j
    · subst i
      simpa [replace] using hlen.le
    · simp [replace, hi]
  · exact ⟨j, Finset.mem_univ _, by simpa [replace] using hlen⟩

/-- Every maximum on the full all-subsets body is strictly zero-sum. -/
theorem full_maximum_zero (v : Tuple E)
    (hv : C53.maximizes lengthSum fullBody v) : total v = 0 := by
  by_contra hn
  obtain ⟨j, hj⟩ := replacement_strict_growth v hn
  exact (not_lt_of_ge (hv.2 (replace v j) (replacement_feasible v j hv.1))) hj

private theorem small_subset_bound (v : Tuple E)
    (h1 : ∀ i, ‖v i‖ ≤ 1) (h2 : ∀ i j, i ≠ j → ‖v i + v j‖ ≤ 1)
    (s : Finset (Fin 5)) (hs : s.card ≤ 2) : ‖subsetSum v s‖ ≤ 1 := by
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with hc | hc | hc
  · have he : s = ∅ := Finset.card_eq_zero.mp hc
    subst s
    simp [subsetSum]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
    simpa [subsetSum] using h1 i
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
    simpa [subsetSum, hij] using h2 i j hij

/-- All 32 subset bounds are exactly the five singleton and ten pair
bounds on the zero-sum subspace. -/
theorem exact_zero_body (v : Tuple E) :
    v ∈ zeroBody ↔ total v = 0 ∧ v ∈ fullBody := by
  constructor
  · rintro ⟨hz, h1, h2⟩
    refine ⟨hz, ?_⟩
    intro s
    by_cases hs : s.card ≤ 2
    · exact small_subset_bound v h1 h2 s hs
    · have hc : sᶜ.card = 5 - s.card := by simp [Finset.card_compl]
      have hb : sᶜ.card ≤ 2 := by omega
      have he : subsetSum v s = -subsetSum v sᶜ := by
        have h := subset_complement v s
        rw [hz] at h
        calc
          subsetSum v s = (subsetSum v sᶜ + subsetSum v s) - subsetSum v sᶜ := by abel
          _ = -subsetSum v sᶜ := by rw [h]; simp
      rw [he, norm_neg]
      exact small_subset_bound v h1 h2 sᶜ hb
  · rintro ⟨hz, hv⟩
    refine ⟨hz, ?_, ?_⟩
    · intro i
      simpa [subsetSum] using hv ({i} : Finset (Fin 5))
    · intro i j hij
      simpa [subsetSum, hij] using hv ({i,j} : Finset (Fin 5))

theorem zero_body_subset_full : (zeroBody : Set (Tuple E)) ⊆ fullBody :=
  fun _ hv => ((exact_zero_body _).mp hv).2

theorem full_maximum_in_zero_body (v : Tuple E)
    (hv : C53.maximizes lengthSum fullBody v) : C53.maximizes lengthSum zeroBody v :=
  ⟨(exact_zero_body v).mpr ⟨full_maximum_zero v hv, hv.1⟩,
    fun w hw => hv.2 w (zero_body_subset_full hw)⟩

/-- Conversely, a maximum of the zero-sum body is a maximum of the full
body; a nonzero-sum competitor can be strictly improved by replacement. -/
theorem zero_maximum_full (v : Tuple E)
    (hv : C53.maximizes lengthSum zeroBody v) : C53.maximizes lengthSum fullBody v := by
  refine ⟨zero_body_subset_full hv.1, ?_⟩
  intro w hw
  by_cases hz : total w = 0
  · exact hv.2 w ((exact_zero_body w).mpr ⟨hz, hw⟩)
  · obtain ⟨j, hj⟩ := replacement_strict_growth w hz
    have hf := replacement_feasible w j hw
    have hb := (exact_zero_body (replace w j)).mpr ⟨replacement_zero w j, hf⟩
    exact hj.le.trans (hv.2 _ hb)

#print axioms replacement_feasible
#print axioms replacement_strict_growth
#print axioms full_maximum_zero
#print axioms exact_zero_body
#print axioms zero_maximum_full

end C53Reduction
