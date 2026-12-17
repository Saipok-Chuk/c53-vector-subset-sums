import C53ExactGraphInputs
import Mathlib.Tactic.LinearCombination

/-! Lemma 13: strict kernel products at an actual maximum. Each of the five
alternating cycles is tested against all stationary multiplier systems.
The remaining moving-circle argument is not asserted here. -/
open scoped BigOperators Matrix
noncomputable section
namespace C53PathOrder
open C53Reduction C53Existence C53KKT C53KKTGram C53SecondOrder
open C53RankBridge C53StressInputs C53ActualGram C53ForbiddenGraphs C53KernelClosure C53GraphLift
abbrev Z := ZeroSum E3
set_option maxHeartbeats 4000000

private theorem sum5 {A : Type*} [AddCommMonoid A] (f : I → A) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;> rfl

private theorem edgeInactive (v : Z) (hg : actualGraph v=path) (i j : I)
    (h : path i j=true) : inactive v i j := by
  have he : actualGraph v i j=true := by rw [hg]; exact h
  exact ((edge_iff v i j).mp he).2

private theorem qNonneg (v : Z) (w : K v 0 → ℝ) (hw : ∀ s, 0≤w s) (i j : I) :
    0≤Q (χ v 0) w i j := by
  classical
  unfold Q
  apply Finset.sum_nonneg
  intro s _
  have hi : 0≤χ v 0 s i := by by_cases h : i∈s.val.val <;> simp [χ,incidence,h]
  have hj : 0≤χ v 0 s j := by by_cases h : j∈s.val.val <;> simp [χ,incidence,h]
  exact mul_nonneg (mul_nonneg (hw s) hi) hj

private theorem pathWeights (v : Z) (hg : actualGraph v=path) (l η : I → ℝ)
    (τ : ℝ) (w : K v 0 → ℝ)
    (hs : ∀ i j, Q (χ v 0) w i j-D v.val i j=η i+η j-τ*l i*l j) :
    Q (χ v 0) w 0 3=τ*((l 0-l 2)*(l 1-l 3)) ∧
    Q (χ v 0) w 1 4=τ*((l 2-l 4)*(l 1-l 3)) ∧
    Q (χ v 0) w 0 2+Q (χ v 0) w 1 3=τ*((l 1-l 2)*(l 0-l 3)) ∧
    Q (χ v 0) w 2 4+Q (χ v 0) w 1 3=τ*((l 1-l 4)*(l 2-l 3)) ∧
    Q (χ v 0) w 0 4+Q (χ v 0) w 1 3=τ*((l 0-l 3)*(l 1-l 4)) := by
  have h01 := hs 0 1
  rw [show D v.val 0 1=0 by norm_num [D]] at h01
  rw [inactive_Q_zero v 0 w 0 1 (by decide) (edgeInactive v hg 0 1 (by decide))] at h01
  have h12 := hs 1 2
  rw [show D v.val 1 2=0 by norm_num [D]] at h12
  rw [inactive_Q_zero v 0 w 1 2 (by decide) (edgeInactive v hg 1 2 (by decide))] at h12
  have h23 := hs 2 3
  rw [show D v.val 2 3=0 by norm_num [D]] at h23
  rw [inactive_Q_zero v 0 w 2 3 (by decide) (edgeInactive v hg 2 3 (by decide))] at h23
  have h34 := hs 3 4
  rw [show D v.val 3 4=0 by norm_num [D]] at h34
  rw [inactive_Q_zero v 0 w 3 4 (by decide) (edgeInactive v hg 3 4 (by decide))] at h34
  have h03 := hs 0 3
  rw [show D v.val 0 3=0 by norm_num [D]] at h03
  have h14 := hs 1 4
  rw [show D v.val 1 4=0 by norm_num [D]] at h14
  have h02 := hs 0 2
  rw [show D v.val 0 2=0 by norm_num [D]] at h02
  have h13 := hs 1 3
  rw [show D v.val 1 3=0 by norm_num [D]] at h13
  have h24 := hs 2 4
  rw [show D v.val 2 4=0 by norm_num [D]] at h24
  have h04 := hs 0 4
  rw [show D v.val 0 4=0 by norm_num [D]] at h04
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith only [h01,h12,h23,h34,h03,h14,h02,h13,h24,h04]

private def cycle1 : M := fun i j =>
  if (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then 1
  else if (i=0 ∧ j=3) ∨ (i=3 ∧ j=0) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) then -1 else 0
private theorem cycle1_test (v : Z) (hg : actualGraph v=path) (l : I → ℝ)
    (hgram : ∀ Δ : M, Δᵀ=Δ → rowsZero Δ → (∀ i, Δ i i=0) →
        (∀ i j, i≠j → ‖v.val i+v.val j‖^2=1 → Δ i j≤0) →
        UniversalZero v Δ → Δ *ᵥ l=0)
    (h03 : ∀ w : K v 0 → ℝ, (∀ s, 0≤w s) →
      (∀ y : Z, objFirst A v y=∑ s : K v 0, w s*constraintFirst B v s.val y) → Q (χ v 0) w 0 3=0)
    : l 0=l 2 ∧ l 3=l 1 := by
  have hz : cycle1 *ᵥ l=0 := by
    apply hgram cycle1
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [cycle1,Matrix.transpose_apply]
    · change cycle1 *ᵥ ones=0
      funext i
      simp only [Matrix.mulVec,dotProduct,ones,mul_one,sum5,Pi.zero_apply]
      fin_cases i <;> norm_num [cycle1]
    · intro i; fin_cases i <;> norm_num [cycle1]
    · intro i j hij ha
      fin_cases i <;> fin_cases j
      · norm_num [cycle1]
      · exact False.elim (edgeInactive v hg 0 1 (by decide) ha)
      · norm_num [cycle1]
      · norm_num [cycle1]
      · norm_num [cycle1]
      · exact False.elim (edgeInactive v hg 1 0 (by decide) ha)
      · norm_num [cycle1]
      · norm_num [cycle1]
      · norm_num [cycle1]
      · norm_num [cycle1]
      · norm_num [cycle1]
      · norm_num [cycle1]
      · norm_num [cycle1]
      · exact False.elim (edgeInactive v hg 2 3 (by decide) ha)
      · norm_num [cycle1]
      · norm_num [cycle1]
      · norm_num [cycle1]
      · exact False.elim (edgeInactive v hg 3 2 (by decide) ha)
      · norm_num [cycle1]
      · norm_num [cycle1]
      · norm_num [cycle1]
      · norm_num [cycle1]
      · norm_num [cycle1]
      · norm_num [cycle1]
      · norm_num [cycle1]
    · intro w hw hs i j hij hd
      fin_cases i <;> fin_cases j
      · exfalso; norm_num [cycle1] at hd
      · exact inactive_Q_zero v 0 w 0 1 (by decide) (edgeInactive v hg 0 1 (by decide))
      · exfalso; norm_num [cycle1] at hd
      · exact h03 w hw hs
      · exfalso; norm_num [cycle1] at hd
      · exact inactive_Q_zero v 0 w 1 0 (by decide) (edgeInactive v hg 1 0 (by decide))
      · exfalso; norm_num [cycle1] at hd
      · exact inactive_Q_zero v 0 w 1 2 (by decide) (edgeInactive v hg 1 2 (by decide))
      · exfalso; norm_num [cycle1] at hd
      · exfalso; norm_num [cycle1] at hd
      · exfalso; norm_num [cycle1] at hd
      · exact inactive_Q_zero v 0 w 2 1 (by decide) (edgeInactive v hg 2 1 (by decide))
      · exfalso; norm_num [cycle1] at hd
      · exact inactive_Q_zero v 0 w 2 3 (by decide) (edgeInactive v hg 2 3 (by decide))
      · exfalso; norm_num [cycle1] at hd
      · change Q (χ v 0) w 3 0=0
        rw [Q_symm (χ v 0) w 3 0]
        exact h03 w hw hs
      · exfalso; norm_num [cycle1] at hd
      · exact inactive_Q_zero v 0 w 3 2 (by decide) (edgeInactive v hg 3 2 (by decide))
      · exfalso; norm_num [cycle1] at hd
      · exfalso; norm_num [cycle1] at hd
      · exfalso; norm_num [cycle1] at hd
      · exfalso; norm_num [cycle1] at hd
      · exfalso; norm_num [cycle1] at hd
      · exfalso; norm_num [cycle1] at hd
      · exfalso; norm_num [cycle1] at hd
  have hrow0 := congrFun hz 0
  simp only [Matrix.mulVec,dotProduct,sum5,Pi.zero_apply] at hrow0
  norm_num [cycle1] at hrow0
  have hrow3 := congrFun hz 3
  simp only [Matrix.mulVec,dotProduct,sum5,Pi.zero_apply] at hrow3
  norm_num [cycle1] at hrow3
  constructor <;> linarith only [hrow0,hrow3]

private def cycle2 : M := fun i j =>
  if (i=3 ∧ j=4) ∨ (i=4 ∧ j=3) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) then 1
  else if (i=1 ∧ j=4) ∨ (i=4 ∧ j=1) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) then -1 else 0
private theorem cycle2_test (v : Z) (hg : actualGraph v=path) (l : I → ℝ)
    (hgram : ∀ Δ : M, Δᵀ=Δ → rowsZero Δ → (∀ i, Δ i i=0) →
        (∀ i j, i≠j → ‖v.val i+v.val j‖^2=1 → Δ i j≤0) →
        UniversalZero v Δ → Δ *ᵥ l=0)
    (h14 : ∀ w : K v 0 → ℝ, (∀ s, 0≤w s) →
      (∀ y : Z, objFirst A v y=∑ s : K v 0, w s*constraintFirst B v s.val y) → Q (χ v 0) w 1 4=0)
    : l 1=l 3 ∧ l 4=l 2 := by
  have hz : cycle2 *ᵥ l=0 := by
    apply hgram cycle2
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [cycle2,Matrix.transpose_apply]
    · change cycle2 *ᵥ ones=0
      funext i
      simp only [Matrix.mulVec,dotProduct,ones,mul_one,sum5,Pi.zero_apply]
      fin_cases i <;> norm_num [cycle2]
    · intro i; fin_cases i <;> norm_num [cycle2]
    · intro i j hij ha
      fin_cases i <;> fin_cases j
      · norm_num [cycle2]
      · norm_num [cycle2]
      · norm_num [cycle2]
      · norm_num [cycle2]
      · norm_num [cycle2]
      · norm_num [cycle2]
      · norm_num [cycle2]
      · exact False.elim (edgeInactive v hg 1 2 (by decide) ha)
      · norm_num [cycle2]
      · norm_num [cycle2]
      · norm_num [cycle2]
      · exact False.elim (edgeInactive v hg 2 1 (by decide) ha)
      · norm_num [cycle2]
      · norm_num [cycle2]
      · norm_num [cycle2]
      · norm_num [cycle2]
      · norm_num [cycle2]
      · norm_num [cycle2]
      · norm_num [cycle2]
      · exact False.elim (edgeInactive v hg 3 4 (by decide) ha)
      · norm_num [cycle2]
      · norm_num [cycle2]
      · norm_num [cycle2]
      · exact False.elim (edgeInactive v hg 4 3 (by decide) ha)
      · norm_num [cycle2]
    · intro w hw hs i j hij hd
      fin_cases i <;> fin_cases j
      · exfalso; norm_num [cycle2] at hd
      · exfalso; norm_num [cycle2] at hd
      · exfalso; norm_num [cycle2] at hd
      · exfalso; norm_num [cycle2] at hd
      · exfalso; norm_num [cycle2] at hd
      · exfalso; norm_num [cycle2] at hd
      · exfalso; norm_num [cycle2] at hd
      · exact inactive_Q_zero v 0 w 1 2 (by decide) (edgeInactive v hg 1 2 (by decide))
      · exfalso; norm_num [cycle2] at hd
      · exact h14 w hw hs
      · exfalso; norm_num [cycle2] at hd
      · exact inactive_Q_zero v 0 w 2 1 (by decide) (edgeInactive v hg 2 1 (by decide))
      · exfalso; norm_num [cycle2] at hd
      · exact inactive_Q_zero v 0 w 2 3 (by decide) (edgeInactive v hg 2 3 (by decide))
      · exfalso; norm_num [cycle2] at hd
      · exfalso; norm_num [cycle2] at hd
      · exfalso; norm_num [cycle2] at hd
      · exact inactive_Q_zero v 0 w 3 2 (by decide) (edgeInactive v hg 3 2 (by decide))
      · exfalso; norm_num [cycle2] at hd
      · exact inactive_Q_zero v 0 w 3 4 (by decide) (edgeInactive v hg 3 4 (by decide))
      · exfalso; norm_num [cycle2] at hd
      · change Q (χ v 0) w 4 1=0
        rw [Q_symm (χ v 0) w 4 1]
        exact h14 w hw hs
      · exfalso; norm_num [cycle2] at hd
      · exact inactive_Q_zero v 0 w 4 3 (by decide) (edgeInactive v hg 4 3 (by decide))
      · exfalso; norm_num [cycle2] at hd
  have hrow1 := congrFun hz 1
  simp only [Matrix.mulVec,dotProduct,sum5,Pi.zero_apply] at hrow1
  norm_num [cycle2] at hrow1
  have hrow4 := congrFun hz 4
  simp only [Matrix.mulVec,dotProduct,sum5,Pi.zero_apply] at hrow4
  norm_num [cycle2] at hrow4
  constructor <;> linarith only [hrow1,hrow4]

private def cycle3 : M := fun i j =>
  if (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then 1
  else if (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) ∨ (i=1 ∧ j=3) ∨ (i=3 ∧ j=1) then -1 else 0
private theorem cycle3_test (v : Z) (hg : actualGraph v=path) (l : I → ℝ)
    (hgram : ∀ Δ : M, Δᵀ=Δ → rowsZero Δ → (∀ i, Δ i i=0) →
        (∀ i j, i≠j → ‖v.val i+v.val j‖^2=1 → Δ i j≤0) →
        UniversalZero v Δ → Δ *ᵥ l=0)
    (h02 : ∀ w : K v 0 → ℝ, (∀ s, 0≤w s) →
      (∀ y : Z, objFirst A v y=∑ s : K v 0, w s*constraintFirst B v s.val y) → Q (χ v 0) w 0 2=0)
    (h13 : ∀ w : K v 0 → ℝ, (∀ s, 0≤w s) →
      (∀ y : Z, objFirst A v y=∑ s : K v 0, w s*constraintFirst B v s.val y) → Q (χ v 0) w 1 3=0)
    : l 0=l 3 ∧ l 2=l 1 := by
  have hz : cycle3 *ᵥ l=0 := by
    apply hgram cycle3
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [cycle3,Matrix.transpose_apply]
    · change cycle3 *ᵥ ones=0
      funext i
      simp only [Matrix.mulVec,dotProduct,ones,mul_one,sum5,Pi.zero_apply]
      fin_cases i <;> norm_num [cycle3]
    · intro i; fin_cases i <;> norm_num [cycle3]
    · intro i j hij ha
      fin_cases i <;> fin_cases j
      · norm_num [cycle3]
      · exact False.elim (edgeInactive v hg 0 1 (by decide) ha)
      · norm_num [cycle3]
      · norm_num [cycle3]
      · norm_num [cycle3]
      · exact False.elim (edgeInactive v hg 1 0 (by decide) ha)
      · norm_num [cycle3]
      · norm_num [cycle3]
      · norm_num [cycle3]
      · norm_num [cycle3]
      · norm_num [cycle3]
      · norm_num [cycle3]
      · norm_num [cycle3]
      · exact False.elim (edgeInactive v hg 2 3 (by decide) ha)
      · norm_num [cycle3]
      · norm_num [cycle3]
      · norm_num [cycle3]
      · exact False.elim (edgeInactive v hg 3 2 (by decide) ha)
      · norm_num [cycle3]
      · norm_num [cycle3]
      · norm_num [cycle3]
      · norm_num [cycle3]
      · norm_num [cycle3]
      · norm_num [cycle3]
      · norm_num [cycle3]
    · intro w hw hs i j hij hd
      fin_cases i <;> fin_cases j
      · exfalso; norm_num [cycle3] at hd
      · exact inactive_Q_zero v 0 w 0 1 (by decide) (edgeInactive v hg 0 1 (by decide))
      · exact h02 w hw hs
      · exfalso; norm_num [cycle3] at hd
      · exfalso; norm_num [cycle3] at hd
      · exact inactive_Q_zero v 0 w 1 0 (by decide) (edgeInactive v hg 1 0 (by decide))
      · exfalso; norm_num [cycle3] at hd
      · exfalso; norm_num [cycle3] at hd
      · exact h13 w hw hs
      · exfalso; norm_num [cycle3] at hd
      · change Q (χ v 0) w 2 0=0
        rw [Q_symm (χ v 0) w 2 0]
        exact h02 w hw hs
      · exfalso; norm_num [cycle3] at hd
      · exfalso; norm_num [cycle3] at hd
      · exact inactive_Q_zero v 0 w 2 3 (by decide) (edgeInactive v hg 2 3 (by decide))
      · exfalso; norm_num [cycle3] at hd
      · exfalso; norm_num [cycle3] at hd
      · change Q (χ v 0) w 3 1=0
        rw [Q_symm (χ v 0) w 3 1]
        exact h13 w hw hs
      · exact inactive_Q_zero v 0 w 3 2 (by decide) (edgeInactive v hg 3 2 (by decide))
      · exfalso; norm_num [cycle3] at hd
      · exfalso; norm_num [cycle3] at hd
      · exfalso; norm_num [cycle3] at hd
      · exfalso; norm_num [cycle3] at hd
      · exfalso; norm_num [cycle3] at hd
      · exfalso; norm_num [cycle3] at hd
      · exfalso; norm_num [cycle3] at hd
  have hrow0 := congrFun hz 0
  simp only [Matrix.mulVec,dotProduct,sum5,Pi.zero_apply] at hrow0
  norm_num [cycle3] at hrow0
  have hrow2 := congrFun hz 2
  simp only [Matrix.mulVec,dotProduct,sum5,Pi.zero_apply] at hrow2
  norm_num [cycle3] at hrow2
  constructor <;> linarith only [hrow0,hrow2]

private def cycle4 : M := fun i j =>
  if (i=3 ∧ j=4) ∨ (i=4 ∧ j=3) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) then 1
  else if (i=2 ∧ j=4) ∨ (i=4 ∧ j=2) ∨ (i=1 ∧ j=3) ∨ (i=3 ∧ j=1) then -1 else 0
private theorem cycle4_test (v : Z) (hg : actualGraph v=path) (l : I → ℝ)
    (hgram : ∀ Δ : M, Δᵀ=Δ → rowsZero Δ → (∀ i, Δ i i=0) →
        (∀ i j, i≠j → ‖v.val i+v.val j‖^2=1 → Δ i j≤0) →
        UniversalZero v Δ → Δ *ᵥ l=0)
    (h24 : ∀ w : K v 0 → ℝ, (∀ s, 0≤w s) →
      (∀ y : Z, objFirst A v y=∑ s : K v 0, w s*constraintFirst B v s.val y) → Q (χ v 0) w 2 4=0)
    (h13 : ∀ w : K v 0 → ℝ, (∀ s, 0≤w s) →
      (∀ y : Z, objFirst A v y=∑ s : K v 0, w s*constraintFirst B v s.val y) → Q (χ v 0) w 1 3=0)
    : l 2=l 3 ∧ l 4=l 1 := by
  have hz : cycle4 *ᵥ l=0 := by
    apply hgram cycle4
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [cycle4,Matrix.transpose_apply]
    · change cycle4 *ᵥ ones=0
      funext i
      simp only [Matrix.mulVec,dotProduct,ones,mul_one,sum5,Pi.zero_apply]
      fin_cases i <;> norm_num [cycle4]
    · intro i; fin_cases i <;> norm_num [cycle4]
    · intro i j hij ha
      fin_cases i <;> fin_cases j
      · norm_num [cycle4]
      · norm_num [cycle4]
      · norm_num [cycle4]
      · norm_num [cycle4]
      · norm_num [cycle4]
      · norm_num [cycle4]
      · norm_num [cycle4]
      · exact False.elim (edgeInactive v hg 1 2 (by decide) ha)
      · norm_num [cycle4]
      · norm_num [cycle4]
      · norm_num [cycle4]
      · exact False.elim (edgeInactive v hg 2 1 (by decide) ha)
      · norm_num [cycle4]
      · norm_num [cycle4]
      · norm_num [cycle4]
      · norm_num [cycle4]
      · norm_num [cycle4]
      · norm_num [cycle4]
      · norm_num [cycle4]
      · exact False.elim (edgeInactive v hg 3 4 (by decide) ha)
      · norm_num [cycle4]
      · norm_num [cycle4]
      · norm_num [cycle4]
      · exact False.elim (edgeInactive v hg 4 3 (by decide) ha)
      · norm_num [cycle4]
    · intro w hw hs i j hij hd
      fin_cases i <;> fin_cases j
      · exfalso; norm_num [cycle4] at hd
      · exfalso; norm_num [cycle4] at hd
      · exfalso; norm_num [cycle4] at hd
      · exfalso; norm_num [cycle4] at hd
      · exfalso; norm_num [cycle4] at hd
      · exfalso; norm_num [cycle4] at hd
      · exfalso; norm_num [cycle4] at hd
      · exact inactive_Q_zero v 0 w 1 2 (by decide) (edgeInactive v hg 1 2 (by decide))
      · exact h13 w hw hs
      · exfalso; norm_num [cycle4] at hd
      · exfalso; norm_num [cycle4] at hd
      · exact inactive_Q_zero v 0 w 2 1 (by decide) (edgeInactive v hg 2 1 (by decide))
      · exfalso; norm_num [cycle4] at hd
      · exfalso; norm_num [cycle4] at hd
      · exact h24 w hw hs
      · exfalso; norm_num [cycle4] at hd
      · change Q (χ v 0) w 3 1=0
        rw [Q_symm (χ v 0) w 3 1]
        exact h13 w hw hs
      · exfalso; norm_num [cycle4] at hd
      · exfalso; norm_num [cycle4] at hd
      · exact inactive_Q_zero v 0 w 3 4 (by decide) (edgeInactive v hg 3 4 (by decide))
      · exfalso; norm_num [cycle4] at hd
      · exfalso; norm_num [cycle4] at hd
      · change Q (χ v 0) w 4 2=0
        rw [Q_symm (χ v 0) w 4 2]
        exact h24 w hw hs
      · exact inactive_Q_zero v 0 w 4 3 (by decide) (edgeInactive v hg 4 3 (by decide))
      · exfalso; norm_num [cycle4] at hd
  have hrow2 := congrFun hz 2
  simp only [Matrix.mulVec,dotProduct,sum5,Pi.zero_apply] at hrow2
  norm_num [cycle4] at hrow2
  have hrow4 := congrFun hz 4
  simp only [Matrix.mulVec,dotProduct,sum5,Pi.zero_apply] at hrow4
  norm_num [cycle4] at hrow4
  constructor <;> linarith only [hrow2,hrow4]

private def cycle5 : M := fun i j =>
  if (i=3 ∧ j=4) ∨ (i=4 ∧ j=3) ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then 1
  else if (i=0 ∧ j=4) ∨ (i=4 ∧ j=0) ∨ (i=1 ∧ j=3) ∨ (i=3 ∧ j=1) then -1 else 0
private theorem cycle5_test (v : Z) (hg : actualGraph v=path) (l : I → ℝ)
    (hgram : ∀ Δ : M, Δᵀ=Δ → rowsZero Δ → (∀ i, Δ i i=0) →
        (∀ i j, i≠j → ‖v.val i+v.val j‖^2=1 → Δ i j≤0) →
        UniversalZero v Δ → Δ *ᵥ l=0)
    (h04 : ∀ w : K v 0 → ℝ, (∀ s, 0≤w s) →
      (∀ y : Z, objFirst A v y=∑ s : K v 0, w s*constraintFirst B v s.val y) → Q (χ v 0) w 0 4=0)
    (h13 : ∀ w : K v 0 → ℝ, (∀ s, 0≤w s) →
      (∀ y : Z, objFirst A v y=∑ s : K v 0, w s*constraintFirst B v s.val y) → Q (χ v 0) w 1 3=0)
    : l 0=l 3 ∧ l 4=l 1 := by
  have hz : cycle5 *ᵥ l=0 := by
    apply hgram cycle5
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [cycle5,Matrix.transpose_apply]
    · change cycle5 *ᵥ ones=0
      funext i
      simp only [Matrix.mulVec,dotProduct,ones,mul_one,sum5,Pi.zero_apply]
      fin_cases i <;> norm_num [cycle5]
    · intro i; fin_cases i <;> norm_num [cycle5]
    · intro i j hij ha
      fin_cases i <;> fin_cases j
      · norm_num [cycle5]
      · exact False.elim (edgeInactive v hg 0 1 (by decide) ha)
      · norm_num [cycle5]
      · norm_num [cycle5]
      · norm_num [cycle5]
      · exact False.elim (edgeInactive v hg 1 0 (by decide) ha)
      · norm_num [cycle5]
      · norm_num [cycle5]
      · norm_num [cycle5]
      · norm_num [cycle5]
      · norm_num [cycle5]
      · norm_num [cycle5]
      · norm_num [cycle5]
      · norm_num [cycle5]
      · norm_num [cycle5]
      · norm_num [cycle5]
      · norm_num [cycle5]
      · norm_num [cycle5]
      · norm_num [cycle5]
      · exact False.elim (edgeInactive v hg 3 4 (by decide) ha)
      · norm_num [cycle5]
      · norm_num [cycle5]
      · norm_num [cycle5]
      · exact False.elim (edgeInactive v hg 4 3 (by decide) ha)
      · norm_num [cycle5]
    · intro w hw hs i j hij hd
      fin_cases i <;> fin_cases j
      · exfalso; norm_num [cycle5] at hd
      · exact inactive_Q_zero v 0 w 0 1 (by decide) (edgeInactive v hg 0 1 (by decide))
      · exfalso; norm_num [cycle5] at hd
      · exfalso; norm_num [cycle5] at hd
      · exact h04 w hw hs
      · exact inactive_Q_zero v 0 w 1 0 (by decide) (edgeInactive v hg 1 0 (by decide))
      · exfalso; norm_num [cycle5] at hd
      · exfalso; norm_num [cycle5] at hd
      · exact h13 w hw hs
      · exfalso; norm_num [cycle5] at hd
      · exfalso; norm_num [cycle5] at hd
      · exfalso; norm_num [cycle5] at hd
      · exfalso; norm_num [cycle5] at hd
      · exfalso; norm_num [cycle5] at hd
      · exfalso; norm_num [cycle5] at hd
      · exfalso; norm_num [cycle5] at hd
      · change Q (χ v 0) w 3 1=0
        rw [Q_symm (χ v 0) w 3 1]
        exact h13 w hw hs
      · exfalso; norm_num [cycle5] at hd
      · exfalso; norm_num [cycle5] at hd
      · exact inactive_Q_zero v 0 w 3 4 (by decide) (edgeInactive v hg 3 4 (by decide))
      · change Q (χ v 0) w 4 0=0
        rw [Q_symm (χ v 0) w 4 0]
        exact h04 w hw hs
      · exfalso; norm_num [cycle5] at hd
      · exfalso; norm_num [cycle5] at hd
      · exact inactive_Q_zero v 0 w 4 3 (by decide) (edgeInactive v hg 4 3 (by decide))
      · exfalso; norm_num [cycle5] at hd
  have hrow0 := congrFun hz 0
  simp only [Matrix.mulVec,dotProduct,sum5,Pi.zero_apply] at hrow0
  norm_num [cycle5] at hrow0
  have hrow4 := congrFun hz 4
  simp only [Matrix.mulVec,dotProduct,sum5,Pi.zero_apply] at hrow4
  norm_num [cycle5] at hrow4
  constructor <;> linarith only [hrow0,hrow4]

/-- The strict products use the same kernel vector in every KKT system. -/
theorem strict_products (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=path) :
    ∃ l : I → ℝ, NoTriple l ∧ (∑ i, l i)=0 ∧ coordMatrix v.val *ᵥ l=0 ∧
      0<(l 0-l 2)*(l 1-l 3) ∧
      0<(l 2-l 4)*(l 1-l 3) ∧
      0<(l 1-l 2)*(l 0-l 3) ∧
      0<(l 1-l 4)*(l 2-l 3) ∧
      0<(l 0-l 3)*(l 1-l 4) := by
  obtain ⟨hsur,l,hker,hl,hn,hkl,hno⟩ := kernel_at_maximum v hm
  have hp := C53FeasibleFamily.positive_at_maximum v.val hm
  have hgram : ∀ Δ : M, Δᵀ=Δ → rowsZero Δ → (∀ i, Δ i i=0) →
        (∀ i j, i≠j → ‖v.val i+v.val j‖^2=1 → Δ i j≤0) → UniversalZero v Δ → Δ *ᵥ l=0 := by
    intro Δ hΔ hr hd ha hu
    exact gram_variation_test v l Δ hm hp hsur hker hl hn hkl hΔ hr hd ha hu
  have hweights (w : K v 0 → ℝ) (hw : ∀ s, 0≤w s)
      (hs : ∀ y : Z, objFirst A v y=∑ s : K v 0, w s*constraintFirst B v s.val y) :
      ∃ τ : ℝ, 0<τ ∧
        Q (χ v 0) w 0 3=τ*((l 0-l 2)*(l 1-l 3)) ∧
        Q (χ v 0) w 1 4=τ*((l 2-l 4)*(l 1-l 3)) ∧
        Q (χ v 0) w 0 2+Q (χ v 0) w 1 3=τ*((l 1-l 2)*(l 0-l 3)) ∧
        Q (χ v 0) w 2 4+Q (χ v 0) w 1 3=τ*((l 1-l 4)*(l 2-l 3)) ∧
        Q (χ v 0) w 0 4+Q (χ v 0) w 1 3=τ*((l 0-l 3)*(l 1-l 4)) := by
    obtain ⟨τ,hτ,η,hη⟩ := actual_signed_stress v 0 w l hm.1 hp hker hl hn hkl hw hs
    exact ⟨τ,hτ,pathWeights v hg l η τ w hη⟩
  obtain ⟨w,hw,hs⟩ := c53_first_order v hm hp
  obtain ⟨τ,hτ,h1,h2,h3,h4,h5⟩ := hweights w hw hs
  have q03 := qNonneg v w hw 0 3
  have q14 := qNonneg v w hw 1 4
  have q02 := qNonneg v w hw 0 2
  have q13 := qNonneg v w hw 1 3
  have q24 := qNonneg v w hw 2 4
  have q04 := qNonneg v w hw 0 4
  have n1 : 0≤(l 0-l 2)*(l 1-l 3) := by
    by_contra! hh
    have hn := mul_neg_of_pos_of_neg hτ hh
    nlinarith only [h1,q03,q14,q02,q13,q24,q04,hn]
  have n2 : 0≤(l 2-l 4)*(l 1-l 3) := by
    by_contra! hh
    have hn := mul_neg_of_pos_of_neg hτ hh
    nlinarith only [h2,q03,q14,q02,q13,q24,q04,hn]
  have n3 : 0≤(l 1-l 2)*(l 0-l 3) := by
    by_contra! hh
    have hn := mul_neg_of_pos_of_neg hτ hh
    nlinarith only [h3,q03,q14,q02,q13,q24,q04,hn]
  have n4 : 0≤(l 1-l 4)*(l 2-l 3) := by
    by_contra! hh
    have hn := mul_neg_of_pos_of_neg hτ hh
    nlinarith only [h4,q03,q14,q02,q13,q24,q04,hn]
  have n5 : 0≤(l 0-l 3)*(l 1-l 4) := by
    by_contra! hh
    have hn := mul_neg_of_pos_of_neg hτ hh
    nlinarith only [h5,q03,q14,q02,q13,q24,q04,hn]
  have p1 : 0<(l 0-l 2)*(l 1-l 3) := by
    by_contra! hneg
    have hz : (l 0-l 2)*(l 1-l 3)=0 := le_antisymm hneg n1
    have z03 (u : K v 0 → ℝ) (hu : ∀ s, 0≤u s)
        (hst : ∀ y : Z, objFirst A v y=∑ s : K v 0, u s*constraintFirst B v s.val y) : Q (χ v 0) u 0 3=0 := by
      obtain ⟨t,ht,e1,e2,e3,e4,e5⟩ := hweights u hu hst
      rw [hz,mul_zero] at e1
      have q03 := qNonneg v u hu 0 3
      linarith only [e1,q03]
    obtain ⟨hA,hB⟩ := cycle1_test v hg l hgram z03
    have he : l 0=l 3 := by
      have hh := n3
      rw [hA,hB] at hh
      have hsq : (l 2-l 1)^2=0 := by nlinarith only [hh,sq_nonneg (l 2-l 1)]
      rw [hA,hB]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact hno 0 3 2 (by decide) (by decide) (by decide) ⟨he,he.symm.trans hA⟩
  have p2 : 0<(l 2-l 4)*(l 1-l 3) := by
    by_contra! hneg
    have hz : (l 2-l 4)*(l 1-l 3)=0 := le_antisymm hneg n2
    have z14 (u : K v 0 → ℝ) (hu : ∀ s, 0≤u s)
        (hst : ∀ y : Z, objFirst A v y=∑ s : K v 0, u s*constraintFirst B v s.val y) : Q (χ v 0) u 1 4=0 := by
      obtain ⟨t,ht,e1,e2,e3,e4,e5⟩ := hweights u hu hst
      rw [hz,mul_zero] at e2
      have q14 := qNonneg v u hu 1 4
      linarith only [e2,q14]
    obtain ⟨hA,hB⟩ := cycle2_test v hg l hgram z14
    have he : l 1=l 4 := by
      have hh := n4
      rw [hA,hB] at hh
      have hsq : (l 3-l 2)^2=0 := by nlinarith only [hh,sq_nonneg (l 3-l 2)]
      rw [hA,hB]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact hno 1 4 3 (by decide) (by decide) (by decide) ⟨he,he.symm.trans hA⟩
  have p3 : 0<(l 1-l 2)*(l 0-l 3) := by
    by_contra! hneg
    have hz : (l 1-l 2)*(l 0-l 3)=0 := le_antisymm hneg n3
    have z02 (u : K v 0 → ℝ) (hu : ∀ s, 0≤u s)
        (hst : ∀ y : Z, objFirst A v y=∑ s : K v 0, u s*constraintFirst B v s.val y) : Q (χ v 0) u 0 2=0 := by
      obtain ⟨t,ht,e1,e2,e3,e4,e5⟩ := hweights u hu hst
      rw [hz,mul_zero] at e3
      have q02 := qNonneg v u hu 0 2
      have q13 := qNonneg v u hu 1 3
      linarith only [e3,q02,q13]
    have z13 (u : K v 0 → ℝ) (hu : ∀ s, 0≤u s)
        (hst : ∀ y : Z, objFirst A v y=∑ s : K v 0, u s*constraintFirst B v s.val y) : Q (χ v 0) u 1 3=0 := by
      obtain ⟨t,ht,e1,e2,e3,e4,e5⟩ := hweights u hu hst
      rw [hz,mul_zero] at e3
      have q02 := qNonneg v u hu 0 2
      have q13 := qNonneg v u hu 1 3
      linarith only [e3,q02,q13]
    obtain ⟨hA,hB⟩ := cycle3_test v hg l hgram z02 z13
    have he : l 0=l 2 := by
      have hh := n1
      rw [hA,hB] at hh
      have hsq : (l 3-l 1)^2=0 := by nlinarith only [hh,sq_nonneg (l 3-l 1)]
      rw [hA,hB]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact hno 0 2 3 (by decide) (by decide) (by decide) ⟨he,he.symm.trans hA⟩
  have p4 : 0<(l 1-l 4)*(l 2-l 3) := by
    by_contra! hneg
    have hz : (l 1-l 4)*(l 2-l 3)=0 := le_antisymm hneg n4
    have z13 (u : K v 0 → ℝ) (hu : ∀ s, 0≤u s)
        (hst : ∀ y : Z, objFirst A v y=∑ s : K v 0, u s*constraintFirst B v s.val y) : Q (χ v 0) u 1 3=0 := by
      obtain ⟨t,ht,e1,e2,e3,e4,e5⟩ := hweights u hu hst
      rw [hz,mul_zero] at e4
      have q13 := qNonneg v u hu 1 3
      have q24 := qNonneg v u hu 2 4
      linarith only [e4,q13,q24]
    have z24 (u : K v 0 → ℝ) (hu : ∀ s, 0≤u s)
        (hst : ∀ y : Z, objFirst A v y=∑ s : K v 0, u s*constraintFirst B v s.val y) : Q (χ v 0) u 2 4=0 := by
      obtain ⟨t,ht,e1,e2,e3,e4,e5⟩ := hweights u hu hst
      rw [hz,mul_zero] at e4
      have q13 := qNonneg v u hu 1 3
      have q24 := qNonneg v u hu 2 4
      linarith only [e4,q13,q24]
    obtain ⟨hA,hB⟩ := cycle4_test v hg l hgram z24 z13
    have he : l 2=l 4 := by
      have hh := n2
      rw [hA,hB] at hh
      have hsq : (l 3-l 1)^2=0 := by nlinarith only [hh,sq_nonneg (l 3-l 1)]
      rw [hA,hB]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact hno 2 4 3 (by decide) (by decide) (by decide) ⟨he,he.symm.trans hA⟩
  have p5 : 0<(l 0-l 3)*(l 1-l 4) := by
    by_contra! hneg
    have hz : (l 0-l 3)*(l 1-l 4)=0 := le_antisymm hneg n5
    have z04 (u : K v 0 → ℝ) (hu : ∀ s, 0≤u s)
        (hst : ∀ y : Z, objFirst A v y=∑ s : K v 0, u s*constraintFirst B v s.val y) : Q (χ v 0) u 0 4=0 := by
      obtain ⟨t,ht,e1,e2,e3,e4,e5⟩ := hweights u hu hst
      rw [hz,mul_zero] at e5
      have q04 := qNonneg v u hu 0 4
      have q13 := qNonneg v u hu 1 3
      linarith only [e5,q04,q13]
    have z13 (u : K v 0 → ℝ) (hu : ∀ s, 0≤u s)
        (hst : ∀ y : Z, objFirst A v y=∑ s : K v 0, u s*constraintFirst B v s.val y) : Q (χ v 0) u 1 3=0 := by
      obtain ⟨t,ht,e1,e2,e3,e4,e5⟩ := hweights u hu hst
      rw [hz,mul_zero] at e5
      have q04 := qNonneg v u hu 0 4
      have q13 := qNonneg v u hu 1 3
      linarith only [e5,q04,q13]
    obtain ⟨hA,hB⟩ := cycle5_test v hg l hgram z04 z13
    have hh := p3
    rw [hA] at hh
    nlinarith only [hh]
  exact ⟨l,hno,hl,hkl,p1,p2,p3,p4,p5⟩

/-- Initial strict order once the common kernel has been oriented. -/
theorem order_of_products (l : I → ℝ)
    (hor : l 3<l 1)
    (h1 : 0<(l 0-l 2)*(l 1-l 3)) (h2 : 0<(l 2-l 4)*(l 1-l 3))
    (h3 : 0<(l 1-l 2)*(l 0-l 3)) (h4 : 0<(l 1-l 4)*(l 2-l 3))
    (h5 : 0<(l 0-l 3)*(l 1-l 4)) :
    l 2<l 0 ∧ l 4<l 2 ∧ l 3<l 0 ∧ l 2<l 1 ∧ l 4<l 1 ∧ l 3<l 2 := by
  have h13 := sub_pos.mpr hor
  have h02 : l 2<l 0 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) h13.le)) h1
  have h24 : l 4<l 2 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) h13.le)) h2
  have h03 : l 3<l 0 := by
    by_contra! h
    have hh : 0≤l 1-l 2 := by linarith
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr h))) h3
  have h12 : l 2<l 1 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr h03.le))) h3
  have h14 : l 4<l 1 := h24.trans h12
  have h23 : l 3<l 2 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h14.le) (sub_nonpos.mpr h))) h4
  exact ⟨h02,h24,h03,h12,h14,h23⟩

#print axioms strict_products
end C53PathOrder
