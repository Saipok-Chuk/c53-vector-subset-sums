import C53
import Mathlib.Tactic.FieldSimp

/-! Additional exact scalar lemmas from Lemmas 3, 4, 8, and 9.
These prove signs and identities, not yet the analytic uniqueness theorem. -/
noncomputable section

namespace C53Scalar

def f (r : ℝ) : ℝ := (1-r)*(3-2*r)/(3+r)
def psi (r : ℝ) : ℝ := 1+2*Real.sqrt r+Real.sqrt (1-r)+Real.sqrt (f r)
def H (r : ℝ) : ℝ := r^6+18*r^5-135*r^4+360*r^3-441*r^2+270*r-81

theorem f_pos (r : ℝ) (hl : 0 ≤ r) (hu : r < 1) : 0 < f r := by
  unfold f
  exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem f_nonneg (r : ℝ) (hl : 0 ≤ r) (hu : r ≤ 1) : 0 ≤ f r := by
  unfold f
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

theorem f_rational_form (r : ℝ) (hr : 0 ≤ r) :
    f r = 2*r-11+36/(r+3) := by
  have hd : 3+r ≠ 0 := by linarith
  have hd' : r+3 ≠ 0 := by linarith
  unfold f
  field_simp [hd, hd'] <;> ring

theorem H_strict_neg (r : ℝ) (hl : 0 ≤ r) (hu : r ≤ 1) : H r < 0 := by
  have hs : 0 ≤ 1-r := by linarith
  have h1 := mul_nonneg hl (pow_nonneg hs 5)
  have h2 := mul_nonneg (pow_nonneg hl 2) (pow_nonneg hs 4)
  have h3 := mul_nonneg (pow_nonneg hl 3) (pow_nonneg hs 3)
  have h4 := mul_nonneg (pow_nonneg hl 4) (pow_nonneg hs 2)
  have h5 := mul_nonneg (pow_nonneg hl 5) hs
  have h6 := pow_nonneg hl 6
  have h0 := pow_nonneg hs 6
  unfold H
  rw [C53.bernstein_expansion]
  by_cases hr : r = 0
  · subst r
    norm_num
  · have hp := pow_pos (lt_of_le_of_ne hl (Ne.symm hr)) 6
    linarith only [h0,h1,h2,h3,h4,h5,h6,hp]

theorem psi_endpoints : psi 0 = 3 ∧ psi 1 = 3 := by
  norm_num [psi, f]

theorem threshold_stronger : (731/200 : ℝ) <
    1 + (3/2 : ℝ)*Real.sqrt 2 + Real.sqrt (2/7) := by
  have a : (707/500 : ℝ) < Real.sqrt 2 := by
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have hn := Real.sqrt_nonneg (2:ℝ)
    by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 707/500 + Real.sqrt 2 by linarith)
    nlinarith only [hs,hp]
  have b : (267/500 : ℝ) < Real.sqrt (2/7) := by
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2/7 by norm_num)
    have hn := Real.sqrt_nonneg (2/7:ℝ)
    by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 267/500 + Real.sqrt (2/7) by linarith)
    nlinarith only [hs,hp]
  linarith

theorem threshold_gt_sqrt13 : Real.sqrt 13 < (731/200 : ℝ) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  have hn := Real.sqrt_nonneg (13:ℝ)
  by_contra! h
  have hp := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ Real.sqrt 13 + 731/200 by linarith)
  nlinarith only [hs,hp]

/-- The exact derivative expression in Lemma 4 at 2/5 is positive.
The identification with the derivative is not part of this lemma. -/
theorem derivative_left_sign :
    0 < Real.sqrt (5/2) - Real.sqrt (5/3)/2 - 161/(289*Real.sqrt (33/85)) := by
  have a : (79/50 : ℝ) < Real.sqrt (5/2) := by
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5/2 by norm_num)
    have hn := Real.sqrt_nonneg (5/2:ℝ)
    by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 79/50+Real.sqrt (5/2) by linarith)
    nlinarith only [hs,hp]
  have b : Real.sqrt (5/3) < (13/10 : ℝ) := by
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5/3 by norm_num)
    have hn := Real.sqrt_nonneg (5/3:ℝ)
    by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ Real.sqrt (5/3)+13/10 by linarith)
    nlinarith only [hs,hp]
  have c : (1610/2601 : ℝ) < Real.sqrt (33/85) := by
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 33/85 by norm_num)
    have hn := Real.sqrt_nonneg (33/85:ℝ)
    by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 1610/2601+Real.sqrt (33/85) by linarith)
    nlinarith only [hs,hp]
  have hp : 0 < (289:ℝ)*Real.sqrt (33/85) := by linarith
  have d : 161/(289*Real.sqrt (33/85)) < (9/10:ℝ) := by
    apply (div_lt_iff₀ hp).mpr
    linarith
  linarith

theorem derivative_right_sign :
    (1 - 23*Real.sqrt 7/49)/Real.sqrt 2 < 0 := by
  have a : (49/23 : ℝ) < Real.sqrt 7 := by
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)
    have hn := Real.sqrt_nonneg (7:ℝ)
    by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 49/23+Real.sqrt 7 by linarith)
    nlinarith only [hs,hp]
  have hp : 0 < Real.sqrt (2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  exact div_neg_of_neg_of_pos (by linarith) hp

theorem slack_sum_upper (F T : ℝ) (hf : 731/200 < F)
    (hFT : F^2 ≤ 5*(10-T)/3) : T < 396917/200000 := by
  have hp := mul_pos (sub_pos.mpr hf) (show 0 < F+731/200 by linarith)
  nlinarith only [hp,hFT]

#print axioms H_strict_neg
#print axioms f_pos
#print axioms psi_endpoints
#print axioms threshold_stronger
#print axioms derivative_left_sign
#print axioms derivative_right_sign
#print axioms slack_sum_upper

end C53Scalar
