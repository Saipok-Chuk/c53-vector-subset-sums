import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
C5-3 companion: checked algebra of the feasible family and a logical
composition lemma. No opaque project proof is installed as an axiom.
The global coverage, class optimization and scalar calculus remain external.
-/

set_option autoImplicit false

noncomputable section

namespace C53

theorem replacement_squared_growth (lengthSq dot totalSq : ℝ)
    (h : 5 * dot ≤ totalSq) :
    lengthSq + (3 / 5 : ℝ) * totalSq ≤ lengthSq - 2 * dot + totalSq := by
  linarith

/-! Coordinates are in the basis with scale factors
√(1-r), √(12r), √(3+r), before division by 2√(3+r). -/

abbrev Triple := ℝ × ℝ × ℝ

def plus (u v : Triple) : Triple :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

def sq (r : ℝ) (u : Triple) : ℝ :=
  u.1 ^ 2 * (1-r) + u.2.1 ^ 2 * (12*r) + u.2.2 ^ 2 * (3+r)

def u0 (r : ℝ) : Triple := (r, 1, -r)
def u1 (r : ℝ) : Triple := (r, -1, -r)
def u2 (r : ℝ) : Triple := (3-r, 0, r-1)
def u3 (_r : ℝ) : Triple := (0, 0, 2)
def u4 (r : ℝ) : Triple := (-3-r, 0, r-1)

theorem family_zero_sum (r : ℝ) :
    plus (plus (plus (plus (u0 r) (u1 r)) (u2 r)) (u3 r)) (u4 r) = (0,0,0) := by
  simp [plus, u0, u1, u2, u3, u4] <;> repeat' constructor <;> ring

theorem squared_norm_table (r : ℝ) :
    sq r (u0 r) = 4*(3+r)*r ∧
    sq r (u1 r) = 4*(3+r)*r ∧
    sq r (u2 r) = 4*(1-r)*(3-2*r) ∧
    sq r (u3 r) = 4*(3+r) ∧
    sq r (u4 r) = 4*(3+r)*(1-r) ∧
    sq r (plus (u0 r) (u1 r)) = 16*r^2 ∧
    sq r (plus (u0 r) (u2 r)) = 4*(3+r) ∧
    sq r (plus (u0 r) (u3 r)) = 4*(3+r) ∧
    sq r (plus (u0 r) (u4 r)) = 4*(3+r) ∧
    sq r (plus (u1 r) (u2 r)) = 4*(3+r) ∧
    sq r (plus (u1 r) (u3 r)) = 4*(3+r) ∧
    sq r (plus (u1 r) (u4 r)) = 4*(3+r) ∧
    sq r (plus (u2 r) (u3 r)) = 4*(3+r)*r + 4*(1-r)*(3-2*r) ∧
    sq r (plus (u2 r) (u4 r)) = 4*(1-r)*(3-2*r) ∧
    sq r (plus (u3 r) (u4 r)) = 4*(3+r) := by
  repeat' constructor <;> simp [sq, plus, u0, u1, u2, u3, u4] <;> ring

theorem unscaled_table_bounds (r : ℝ) (hl : 0 ≤ r) (hu : r ≤ 1) :
    4*(3+r)*r ≤ 4*(3+r) ∧
    4*(3+r)*(1-r) ≤ 4*(3+r) ∧
    4*(1-r)*(3-2*r) ≤ 4*(3+r) ∧
    16*r^2 ≤ 4*(3+r) ∧
    4*(3+r)*r + 4*(1-r)*(3-2*r) ≤ 4*(3+r) := by
  have h1 : 0 ≤ (3+r)*(1-r) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (3+r)*r := mul_nonneg (by linarith) hl
  have h3 : 0 ≤ r*(3-r) := mul_nonneg hl (by linarith)
  have h4 : 0 ≤ (1-r)*(4*r+3) := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ r*(1-r) := mul_nonneg hl (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals nlinarith only [h1,h2,h3,h4,h5]

theorem threshold_arithmetic :
    Real.sqrt 13 < 1 + (3 / 2 : ℝ) * Real.sqrt 2 + Real.sqrt (2/7) := by
  have h2 : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h7 : (Real.sqrt (2/7))^2 = (2/7 : ℝ) := Real.sq_sqrt (by norm_num)
  have h13 : (Real.sqrt 13)^2 = (13 : ℝ) := Real.sq_sqrt (by norm_num)
  have p2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have p7 : 0 ≤ Real.sqrt (2/7) := Real.sqrt_nonneg _
  have a : (7/5 : ℝ) < Real.sqrt 2 := by
    by_contra! h
    have hprod : 0 ≤ (7/5 - Real.sqrt 2) * (7/5 + Real.sqrt 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hprod, h2]
  have b : (8/15 : ℝ) < Real.sqrt (2/7) := by
    by_contra! h
    have hprod : 0 ≤ (8/15 - Real.sqrt (2/7)) * (8/15 + Real.sqrt (2/7)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hprod, h7]
  have c : Real.sqrt 13 < (109/30 : ℝ) := by
    by_contra! h
    have hprod : 0 ≤ (Real.sqrt 13 - 109/30) * (Real.sqrt 13 + 109/30) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hprod, h13]
  linarith

def maximizes {α : Type} (F : α → ℝ) (S : Set α) (v : α) : Prop :=
  v ∈ S ∧ ∀ w ∈ S, F w ≤ F v

/-- This is only the final deduction. The hypotheses are explicit:
global coverage, reduction inside X, the reconstructed classification,
and existence of a global maximum. -/
theorem conclude_with_explicit_inputs {α : Type} (F : α → ℝ)
    (K X Y orbit : Set α)
    (hYX : Y ⊆ X) (hXK : X ⊆ K)
    (cover : ∀ v, maximizes F K v → v ∈ X)
    (reduce : ∀ v, maximizes F X v → v ∈ Y)
    (classify : ∀ v, maximizes F Y v ↔ v ∈ orbit)
    (existsMax : ∃ v, maximizes F K v) (v : α) :
    maximizes F K v ↔ v ∈ orbit := by
  have restrictMax (w : α) (hw : maximizes F K w) : maximizes F Y w := by
    have hx : maximizes F X w :=
      ⟨cover w hw, fun q hq => hw.2 q (hXK hq)⟩
    exact ⟨reduce w hx, fun q hq => hx.2 q (hYX hq)⟩
  constructor
  · intro hv
    exact (classify v).mp (restrictMax v hv)
  · intro hv
    obtain ⟨w, hw⟩ := existsMax
    have hvY : maximizes F Y v := (classify v).mpr hv
    have hwY : maximizes F Y w := restrictMax w hw
    exact ⟨hXK (hYX hvY.1), fun q hq => le_trans (hw.2 q hq) (hvY.2 w hwY.1)⟩

/-- Exact coefficient identity for the Bernstein expansion in the calculus lemma. -/
theorem bernstein_expansion (r : ℝ) :
    r^6+18*r^5-135*r^4+360*r^3-441*r^2+270*r-81 =
      -81*(1-r)^6 - 216*r*(1-r)^5 - 306*r^2*(1-r)^4
      - 324*r^3*(1-r)^3 - 216*r^4*(1-r)^2 - 72*r^5*(1-r) - 8*r^6 := by
  ring

#print axioms replacement_squared_growth
#print axioms bernstein_expansion
#print axioms family_zero_sum
#print axioms squared_norm_table
#print axioms unscaled_table_bounds
#print axioms threshold_arithmetic
#print axioms conclude_with_explicit_inputs

end C53
