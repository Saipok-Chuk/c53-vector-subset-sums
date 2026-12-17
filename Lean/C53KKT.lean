import C53SecondOrder
import C53Reduction
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity

/-! Instantiate the norm-constrained multiplier theorem on exactly the
zero-sum five-vector problem. There are five singleton and ten unordered
pair constraints, not repeated ordered pairs. -/
open scoped BigOperators
noncomputable section
namespace C53KKT
set_option maxHeartbeats 2000000
open C53Reduction C53SecondOrder
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def totalLinear : Tuple V →ₗ[ℝ] V where
  toFun := total
  map_add' x y := by simp [total,Pi.add_apply,Finset.sum_add_distrib]
  map_smul' c x := by simp [total,Pi.smul_apply,Finset.smul_sum]

abbrev ZeroSum (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  (totalLinear (V := V)).ker

def ConstraintIndex := {s : Finset (Fin 5) // s.card=1 ∨ s.card=2}

noncomputable instance : Fintype ConstraintIndex := by
  classical
  unfold ConstraintIndex
  infer_instance

noncomputable instance : DecidableEq ConstraintIndex := by
  classical
  unfold ConstraintIndex
  infer_instance

def A (i : Fin 5) : ZeroSum V →ₗ[ℝ] V where
  toFun v := v.val i
  map_add' x y := rfl
  map_smul' c x := rfl

def B (s : ConstraintIndex) : ZeroSum V →ₗ[ℝ] V where
  toFun v := subsetSum v.val s.val
  map_add' x y := by simp [subsetSum,Pi.add_apply,Finset.sum_add_distrib]
  map_smul' c x := by simp [subsetSum,Pi.smul_apply,Finset.smul_sum]

private theorem norm_le_iff_sq (v : V) : ‖v‖≤1 ↔ ‖v‖^2≤1 := by
  have hn := norm_nonneg v
  constructor
  · intro h
    have hh := mul_nonneg (sub_nonneg.mpr h) (show 0≤1+‖v‖ by linarith)
    nlinarith only [hh]
  · intro h
    by_contra! h'
    have hh := mul_pos (sub_pos.mpr h') (show 0<‖v‖+1 by linarith)
    nlinarith only [hh,h]

theorem objective_eq (v : ZeroSum V) : objective A v=lengthSum v.val := rfl

theorem feasible_iff (v : ZeroSum V) :
    (∀ s : ConstraintIndex, ‖B s v‖^2≤1) ↔ v.val∈zeroBody := by
  classical
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · exact v.property
    · intro i
      let s : ConstraintIndex := ⟨{i},by simp⟩
      have hh := (norm_le_iff_sq (B s v)).mpr (h s)
      simpa [B,s,subsetSum] using hh
    · intro i j hij
      let s : ConstraintIndex := ⟨{i,j},by simp [hij]⟩
      have hh := (norm_le_iff_sq (B s v)).mpr (h s)
      simpa [B,s,subsetSum,hij] using hh
  · intro h s
    apply (norm_le_iff_sq (B s v)).mp
    exact (zero_body_subset_full h) s.val

/-- The second-order necessary condition of Lemma 10 for global maxima,
with weights only on active constraints with zero first variation. -/
theorem c53_second_order (v z : ZeroSum V)
    (hmax : C53.maximizes lengthSum zeroBody v.val)
    (hv : ∀ i : Fin 5, 0<‖v.val i‖)
    (hz : objFirst A v z=0)
    (hc : ∀ s : ConstraintIndex, ‖B s v‖^2=1 → constraintFirst B v s z≤0) :
    ∃ w : Critical B v z → ℝ, (∀ s, 0≤w s) ∧
      (∀ y : ZeroSum V, objFirst A v y=∑ s : Critical B v z, w s*constraintFirst B v s.val y) ∧
      objSecond A v z≤∑ s : Critical B v z, w s*‖B s.val z‖^2 := by
  have hfeas : ∀ s : ConstraintIndex, ‖B s v‖^2≤1 := (feasible_iff v).mpr hmax.1
  have hm : ∀ y : ZeroSum V, (∀ s : ConstraintIndex, ‖B s y‖^2≤1) →
      objective A y≤objective A v := by
    intro y hy
    rw [objective_eq,objective_eq]
    exact hmax.2 y.val ((feasible_iff y).mp hy)
  exact second_order_multipliers (A (V := V)) (B (V := V)) v z hv hfeas hm hz hc

/-- First-order multipliers (z=0, hence all active constraints). -/
theorem c53_first_order (v : ZeroSum V)
    (hmax : C53.maximizes lengthSum zeroBody v.val)
    (hv : ∀ i : Fin 5, 0<‖v.val i‖) :
    ∃ w : Critical B v 0 → ℝ, (∀ s, 0≤w s) ∧
      ∀ y : ZeroSum V, objFirst A v y=∑ s : Critical B v 0, w s*constraintFirst B v s.val y := by
  obtain ⟨w,hw,hs,_⟩ := c53_second_order v 0 hmax hv (by simp) (by intro s _; simp)
  exact ⟨w,hw,hs⟩

/-- Evaluation in the radial direction gives the exact identity
sum of KKT weights = sum of the five lengths. This also holds for a
second-order multiplier supported on a smaller active set. -/
theorem sum_weights (v z : ZeroSum V) (w : Critical B v z → ℝ)
    (hv : ∀ i : Fin 5, 0<‖v.val i‖)
    (hs : ∀ y : ZeroSum V, objFirst A v y=∑ s : Critical B v z, w s*constraintFirst B v s.val y) :
    (∑ s : Critical B v z, w s)=lengthSum v.val := by
  have h := hs v
  have hleft : objFirst A v v=lengthSum v.val := by
    change (∑ i : Fin 5, inner ℝ (v.val i) (v.val i)/‖v.val i‖)=∑ i, ‖v.val i‖
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_self_eq_norm_sq]
    field_simp [ne_of_gt (hv i)] <;> ring
  rw [hleft] at h
  have hright : (∑ s : Critical B v z, w s*constraintFirst B v s.val v)=∑ s : Critical B v z, w s := by
    apply Finset.sum_congr rfl
    intro s _
    change w s*inner ℝ (B s.val v) (B s.val v)=w s
    rw [real_inner_self_eq_norm_sq,s.property.1,mul_one]
  rw [hright] at h
  exact h.symm

#print axioms feasible_iff
#print axioms c53_first_order
#print axioms c53_second_order
#print axioms sum_weights
end C53KKT
