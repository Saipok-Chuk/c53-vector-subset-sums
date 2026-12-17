import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Linear-algebraic bridge in Lemmas 10 and 11. The projector and right
inverse assumptions are explicit; the rank-to-projector construction
and the analytic second-order condition are separate obligations. -/
open scoped Matrix BigOperators
noncomputable section
namespace C53Tangent

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- A symmetric matrix whose columns belong to a fixed line is rank-one
with the same vector on the two sides. -/
theorem symmetric_line (A : Matrix n n ℝ) (l : n → ℝ)
    (hs : ∀ i j, A i j=A j i) (hn : ∃ i, l i≠0)
    (hc : ∀ j, ∃ t : ℝ, ∀ i, A i j=t*l i) :
    ∃ κ : ℝ, ∀ i j, A i j=κ*l i*l j := by
  obtain ⟨k,hk⟩ := hn
  choose t ht using hc
  refine ⟨t k/l k,?_⟩
  intro i j
  have h : t j*l k=t k*l j := by rw [← ht j k,← ht k j,hs k j]
  have h' : t j=t k/l k*l j := by
    calc
      t j = (t j*l k)/l k := by field_simp [hk]
      _ = (t k*l j)/l k := by rw [h]
      _ = t k/l k*l j := by ring
  rw [ht j i,h']; ring

/-- Centering removes precisely the row- and column-constant parts. -/
def rowMean (A : Matrix (Fin 5) (Fin 5) ℝ) (i : Fin 5) : ℝ := (∑ j, A i j)/5

def allMean (A : Matrix (Fin 5) (Fin 5) ℝ) : ℝ := (∑ i, rowMean A i)/5

def centered (A : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => A i j-rowMean A i-rowMean A j+allMean A

theorem centered_stress_decomposition (A : Matrix (Fin 5) (Fin 5) ℝ)
    (l : Fin 5 → ℝ) (κ : ℝ) (h : ∀ i j, centered A i j=κ*l i*l j) :
    ∃ η : Fin 5 → ℝ, ∀ i j, A i j=κ*l i*l j+η i+η j := by
  refine ⟨fun i => rowMean A i-allMean A/2,?_⟩
  intro i j
  have hh := h i j
  unfold centered at hh
  linarith

/-- The diagonal identity of (S) is derived, not assumed. The diagonal
of pairWeight is zero; its row sum counts all incident pair weights. -/
theorem stress_diagonal (l length η wi : Fin 5 → ℝ) (w : Matrix (Fin 5) (Fin 5) ℝ)
    (τ : ℝ) (hs : (∑ j, l j)=0) (hdiag : ∀ i, w i i=0)
    (hoff : ∀ i j, i≠j → w i j=η i+η j-τ*l i*l j)
    (h : ∀ i, wi i+(∑ j, w i j)-1/(length i) = -τ*(l i)^2+2*η i) :
    ∀ i, 1/(length i)=wi i+η i+(∑ j, η j)+2*τ*(l i)^2 := by
  intro i
  have hsum : (∑ j, w i j) = 3*η i+(∑ j, η j)+τ*(l i)^2 := by
    have hsum' : (∑ j, w i j) = (∑ j, (η i+η j-τ*l i*l j)) - (2*η i-τ*(l i)^2) := by
      have hh : (∑ j, w i j) + (2*η i-τ*(l i)^2) = ∑ j, (η i+η j-τ*l i*l j) := by
        calc
          _ = (∑ j, w i j) + ∑ j : Fin 5, (if j=i then (2*η i-τ*(l i)^2) else 0) := by simp
          _ = ∑ j, (w i j + if j=i then (2*η i-τ*(l i)^2) else 0) := by rw [Finset.sum_add_distrib]
          _ = _ := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases he : j=i
            · subst j; simp [hdiag] <;> ring
            · simp [he,hoff i j (Ne.symm he)]
      linarith
    rw [hsum',Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hs]
    norm_num [Finset.sum_const,nsmul_eq_mul] <;> ring
  linarith only [h i,hsum]

/-- Explicit tangent realization for a symmetric perturbation with zero
kernel block. Here R is a right inverse of V with symmetric R*V. This
proves the matrix identity independently of an optimization argument. -/
theorem realize_gram_tangent (V : Matrix m n ℝ) (R : Matrix n m ℝ)
    (Δ : Matrix n n ℝ) (hP : (R*V)ᵀ=R*V) (hΔ : Δᵀ=Δ)
    (hK : (1-R*V)*Δ*(1-R*V)=0) :
    ∃ Z : Matrix m n ℝ, Vᵀ*Z+Zᵀ*V=Δ := by
  let P := R*V
  let Z := Rᵀ*(Δ-(1/2:ℝ) • (Δ*P))
  have hPt : Pᵀ=P := hP
  have hsplit : P*Δ+Δ*P-P*Δ*P=Δ := by
    have he : (1-P)*Δ*(1-P)=Δ-(P*Δ+Δ*P-P*Δ*P) := by noncomm_ring
    have hk : (1-P)*Δ*(1-P)=0 := hK
    rw [hk] at he
    exact (sub_eq_zero.mp he.symm).symm
  have hv : Vᵀ*Rᵀ=P := by rw [← Matrix.transpose_mul]; exact hPt
  have h1 : Vᵀ*Z=P*Δ-(1/2:ℝ) • (P*Δ*P) := by
    dsimp [Z]
    rw [← Matrix.mul_assoc,hv,Matrix.mul_sub,Matrix.mul_smul] <;> simp only [Matrix.mul_assoc]
  have h2 : Zᵀ*V=Δ*P-(1/2:ℝ) • (P*Δ*P) := by
    have ht := congrArg Matrix.transpose h1
    simpa [Matrix.transpose_mul,hPt,hΔ,Matrix.mul_assoc] using ht
  refine ⟨Z,?_⟩
  rw [h1,h2]
  ext i j
  have h := congrArg (fun A : Matrix n n ℝ => A i j) hsplit
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at h ⊢
  linarith

/-- Last step of Lemma 11: if the second-order test has forced Zλ=0,
the realized Gram tangent annihilates λ. -/
theorem tangent_annihilates (V Z : Matrix m n ℝ) (Δ : Matrix n n ℝ)
    (l : n → ℝ) (hΔ : Vᵀ*Z+Zᵀ*V=Δ)
    (hV : V *ᵥ l=0) (hZ : Z *ᵥ l=0) : Δ *ᵥ l=0 := by
  rw [← hΔ,Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hV,hZ]
  simp

/-- A positive stress coefficient and a nonpositive Lagrangian curvature
force a squared tangent norm to vanish. -/
theorem curvature_forces_zero (τ s : ℝ) (hτ : 0<τ) (hs : 0≤s)
    (h : τ*s≤0) : s=0 := by
  by_contra hn
  exact (not_lt_of_ge h) (mul_pos hτ (lt_of_le_of_ne hs (Ne.symm hn)))

#print axioms symmetric_line
#print axioms centered_stress_decomposition
#print axioms stress_diagonal
#print axioms realize_gram_tangent
#print axioms tangent_annihilates
end C53Tangent
