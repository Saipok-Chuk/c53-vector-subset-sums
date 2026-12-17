import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Exact scalar checks used in the five-graph argument. The hypotheses
state the output of the geometric reductions; this module does not prove
the reductions, differentiability assertions, or the global extremal claim. -/
namespace C53Closure

theorem k1_symmetric_difference (t : ℝ) :
    (4 - 3*t/2)^2*(3-2*t) - (1-t/4)*(7-17*t/4)^2 =
    (t^3 - 140*t^2 + 240*t - 64)/64 := by ring

theorem k1_symmetric_polynomial_pos (t : ℝ) (ht : 2/3 < t) (ht1 : t < 1) :
    0 < t^3 - 140*t^2 + 240*t - 64 := by
  have hp : 0 < t := by linarith
  have hc := pow_pos hp 3
  have hs := mul_pos hp (sub_pos.mpr ht1)
  nlinarith

theorem k1_symmetric_squared_comparison (t : ℝ) (ht : 2/3 < t) (ht1 : t < 1) :
    (1-t/4)*(7-17*t/4)^2 < (4 - 3*t/2)^2*(3-2*t) := by
  have h := k1_symmetric_polynomial_pos t ht ht1
  have e := k1_symmetric_difference t
  linarith

theorem p5_unit_centre_positive (p q u v : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hpu : p^2 < v) (hqu : q^2 < u) :
    0 < (v^2-p^4)*q^3 + (u^2-q^4)*p^3 := by
  have hh (x y : ℝ) (hxy : x^2 < y) : 0 < y^2-x^4 := by
    have hs : 0 < y + x^2 := by nlinarith [sq_nonneg x]
    nlinarith [mul_pos (sub_pos.mpr hxy) hs]
  exact add_pos (mul_pos (hh p v hpu) (pow_pos hq 3))
    (mul_pos (hh q u hqu) (pow_pos hp 3))

theorem k1_asymmetric_incompatible (A Q S t C k : ℝ)
    (hA : A ≤ 1) (hQ₀ : 0 < Q) (hQ₁ : Q < 1)
    (hS : 1331/4000 < S) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hC : 1 < C) (hk₀ : 0 < k) (hk₁ : k < 17/150) :
    A*Q/S ≠ 1/t+C^2/(4*k) := by
  have hs₀ : 0 < S := by linarith
  have hks : 0 < 4*k := by linarith
  have hAQ : A*Q < 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hA) hQ₀.le]
  have hLeft : A*Q/S < 4000/1331 := by
    apply (div_lt_iff₀ hs₀).2
    linarith
  have ht : (1 : ℝ) < 1/t := by
    apply (lt_div_iff₀ ht₀).2
    simpa using ht₁
  have hcs : 1 < C^2 := by nlinarith [sq_nonneg (C-1)]
  have hRight : (75/34 : ℝ) < C^2/(4*k) := by
    apply (lt_div_iff₀ hks).2
    linarith
  intro he
  linarith

theorem bull_epsilon_polynomial_pos (z : ℝ) (hz : 0 < z) :
    0 < 1024 - 4928*z + 6790*z^2 + 1875*z^3 := by
  have hc := pow_pos hz 3
  nlinarith [sq_nonneg (13580*z - 4928)]

theorem bull_epsilon_compensation (z : ℝ) (hz : 0 < z) :
    (8/5) * ((1-z)*(5+4*z)/(3*(2+z))) < ((48-25*z)/40)^2 := by
  have hp : 0 < (2 : ℝ) + z := by linarith
  apply (mul_lt_mul_iff_left₀ hp).mp
  have he : (8/5) * ((1-z)*(5+4*z)/(3*(2+z))) * (2+z) =
      (8/15)*(1-z)*(5+4*z) := by
    field_simp [ne_of_gt hp] <;> ring
  rw [he]
  nlinarith [bull_epsilon_polynomial_pos z hz]

theorem fork_scalar_contradiction (u x k₂ : ℝ) (hx : 0 < x)
    (hu : 3/5 < 1-u) (hx' : x < 3/20) (hk : x/6 < k₂) :
    ¬ (4*(1-u)*k₂ ≤ x^2) := by
  intro h
  have hw : 0 < 1-u := by linarith
  have ha := mul_pos hw (sub_pos.mpr hk)
  have hb := mul_pos hx (sub_pos.mpr hu)
  have hc := mul_pos hx (show 0 < (2/5 : ℝ)-x by linarith)
  nlinarith

theorem two_leaves_chord_bound (k t : ℝ) (hk₁ : k < 1)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ k) :
    ((1-k*t)/(1-t))^2 ≤ 1+(2+k)*t := by
  have hd : 0 < 1-t := by linarith
  have hkt : 0 ≤ (k-t)*((3:ℝ)-(2+k)*t) := by
    apply mul_nonneg (sub_nonneg.mpr ht₁)
    have ha : 0 ≤ (1-k)*t := mul_nonneg (by linarith) ht₀
    nlinarith
  have he :
      (1+(2+k)*t)*(1-t)^2-(1-k*t)^2 =
        t*((k-t)*(3-(2+k)*t)) := by ring
  have h : (1-k*t)^2 ≤ (1+(2+k)*t)*(1-t)^2 := by
    linarith [mul_nonneg ht₀ hkt]
  rw [div_pow]
  exact (div_le_iff₀ (pow_pos hd 2)).2 h

theorem tail_trace_positive (p s t : ℝ) (hp : 0 ≤ p) (hs : 0 < s)
    (ht : 0 < t) : 0 < (1+p+s+t)^2-s*t+p := by
  have hst := mul_pos hs ht
  have hpst := mul_nonneg hp (show 0 ≤ s+t by linarith)
  nlinarith [sq_nonneg p, sq_nonneg (s-t)]

theorem bull_asymmetric_incompatible (A J S t C k : ℝ)
    (hA : A ≤ 1) (hJ₀ : 0 < J) (hJ₁ : J < 3/4)
    (hS : 1331/4000 < S) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hC : 1 < C) (hk₀ : 0 < k) (hk₁ : k < 1/6) :
    A*J/S ≠ 1/t+C^2/(4*k) := by
  have hs₀ : 0 < S := by linarith
  have hks : 0 < 4*k := by linarith
  have hAJ : A*J < 3/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hA) hJ₀.le]
  have hLeft : A*J/S < 3000/1331 := by
    apply (div_lt_iff₀ hs₀).2
    linarith
  have ht : (1 : ℝ) < 1/t := by
    apply (lt_div_iff₀ ht₀).2
    simpa using ht₁
  have hcs : 1 < C^2 := by nlinarith [sq_nonneg (C-1)]
  have hRight : (3/2 : ℝ) < C^2/(4*k) := by
    apply (lt_div_iff₀ hks).2
    linarith
  intro he
  linarith

#print axioms k1_symmetric_squared_comparison
#print axioms p5_unit_centre_positive
#print axioms k1_asymmetric_incompatible
#print axioms bull_epsilon_compensation
#print axioms bull_asymmetric_incompatible
#print axioms fork_scalar_contradiction
#print axioms two_leaves_chord_bound
#print axioms tail_trace_positive

end C53Closure
