import C53Scalar
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Order.IntermediateValue

/-! Lemma 4: a direct second-derivative bound, followed by the analytic
maximum argument. No uniqueness or differentiability hypothesis is assumed.
The polynomial certificate avoids differentiating a third time. -/
noncomputable section
namespace C53Calculus
open C53Scalar Set Filter
open scoped Topology

private def fp (r : ℝ) := 2 - 36 / (r+3)^2
private def fpp (r : ℝ) := 72 / (r+3)^3
private def b1 (r : ℝ) := fp r / (2*Real.sqrt (f r))
private def b2 (r : ℝ) :=
  (2*(Real.sqrt (f r))^2*fpp r - (fp r)^2)/(4*(Real.sqrt (f r))^3)

def psiD (r : ℝ) := 1/Real.sqrt r - 1/(2*Real.sqrt (1-r)) + b1 r

def psiDD (r : ℝ) :=
  -(1/(2*(Real.sqrt r)^3)) - 1/(4*(Real.sqrt (1-r))^3) + b2 r

private theorem f_hasDeriv (r : ℝ) (hr : 0 ≤ r) : HasDerivAt f (fp r) r := by
  have h := hasDerivAt_id r
  have hd : 3+r ≠ 0 := by linarith
  have hd' : r+3 ≠ 0 := by linarith
  have hn := ((hasDerivAt_const r (1:ℝ)).sub h).mul
    ((hasDerivAt_const r (3:ℝ)).sub (h.const_mul 2))
  have hh := hn.div ((hasDerivAt_const r (3:ℝ)).add h) hd
  convert hh using 1 <;>
    first
    | rfl
    | (funext t; rfl)
    | (funext t; simp [f, fp, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, id] <;> ring)
    | ((try simp [f, fp, id]) <;> (try dsimp) <;> (try field_simp [hd,hd']) <;> ring)

private theorem fp_hasDeriv (r : ℝ) (hr : 0 ≤ r) : HasDerivAt fp (fpp r) r := by
  have hd : r+3 ≠ 0 := by linarith
  have h := ((hasDerivAt_id r).add_const 3).pow 2
  have hh := (hasDerivAt_const r (2:ℝ)).sub
    ((hasDerivAt_const r (36:ℝ)).div h (pow_ne_zero 2 hd))
  convert hh using 1 <;>
    first
    | rfl
    | (funext t; rfl)
    | (funext t; simp [fp, fpp, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, id] <;> ring)
    | ((try simp [fp, fpp, id]) <;> (try dsimp) <;> (try field_simp [hd]) <;> ring)

private theorem sqrt_f_hasDeriv (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    HasDerivAt (fun x => Real.sqrt (f x)) (b1 r) r :=
  (f_hasDeriv r hr).sqrt (ne_of_gt (f_pos r hr hr'))

private theorem b1_hasDeriv (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    HasDerivAt b1 (b2 r) r := by
  have hs : 0 < Real.sqrt (f r) := Real.sqrt_pos.2 (f_pos r hr hr')
  have hh := (fp_hasDeriv r hr).div ((sqrt_f_hasDeriv r hr hr').const_mul 2)
    (show 2 * Real.sqrt (f r) ≠ 0 by positivity)
  convert hh using 1 <;>
    first
    | rfl
    | (funext t; rfl)
    | (funext t; simp [b1, b2, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, id] <;> ring)
    | ((try simp [b1, b2, id]) <;> (try dsimp) <;> (try field_simp [ne_of_gt hs]) <;> ring)

/-- Direct rational certificate for the bound on the second derivative. -/
theorem b2_polynomial_certificate (r : ℝ) (hr : 0 ≤ r) :
    (r+3)^4 * (4*(f r)^2 - 3*(2*f r*fpp r-(fp r)^2)) =
       16*r^3*(r^3+r^2-11*r+12) := by
  have hd : 3+r ≠ 0 := by linarith
  have hd' : r+3 ≠ 0 := by linarith
  unfold f fp fpp
  field_simp [hd,hd'] <;> ring

private theorem f_le_one (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : f r ≤ 1 := by
  unfold f
  apply (div_le_iff₀ (show 0 < 3+r by linarith)).2
  nlinarith only [mul_nonneg hr (show 0 ≤ 3-r by linarith)]

theorem b2_le_third (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) : b2 r ≤ 1/3 := by
  have hs : 0 < Real.sqrt (f r) := Real.sqrt_pos.2 (f_pos r hr hr')
  have hs2 := Real.sq_sqrt (f_pos r hr hr').le
  have hs1 : Real.sqrt (f r) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (f_le_one r hr hr'.le)
  have hpoly : 0 ≤ 16*r^3*(r^3+r^2-11*r+12) := by
    apply mul_nonneg (by positivity)
    have h3 := pow_nonneg hr 3
    nlinarith only [h3, sq_nonneg r, hr'.le]
  have hcert := b2_polynomial_certificate r hr
  have hn : 0 ≤ 4*(f r)^2 - 3*(2*f r*fpp r-(fp r)^2) := by
    by_contra! h
    have hh := mul_neg_of_pos_of_neg (pow_pos (show 0 < r+3 by linarith) 4) h
    linarith only [hh,hcert,hpoly]
  have hc : (f r)^2 ≤ (Real.sqrt (f r))^3 := by
    have h := mul_nonneg (pow_nonneg hs.le 3) (sub_nonneg.mpr hs1)
    calc
      (f r)^2 = (Real.sqrt (f r))^4 := by calc
        (f r)^2 = ((Real.sqrt (f r))^2)^2 := congrArg (fun x : ℝ => x^2) hs2.symm
        _ = (Real.sqrt (f r))^4 := by ring
      _ ≤ (Real.sqrt (f r))^3 := by nlinarith only [h]
  unfold b2
  apply (div_le_iff₀ (show 0 < 4*(Real.sqrt (f r))^3 by positivity)).2
  rw [hs2]
  linarith only [hn,hc]

private theorem one_sub_hasDeriv (r : ℝ) :
    HasDerivAt (fun x : ℝ => 1-x) (-1) r := by
  convert (hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r) using 1 <;>
    first | rfl | (funext t; rfl) | norm_num

theorem psi_hasDeriv (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    HasDerivAt psi (psiD r) r := by
  have ha := Real.hasDerivAt_sqrt (ne_of_gt hr)
  have hb := (one_sub_hasDeriv r).sqrt (show 1-r ≠ 0 by linarith)
  have hc := sqrt_f_hasDeriv r hr.le hr'
  have hh := (((hasDerivAt_const r (1:ℝ)).add (ha.const_mul 2)).add hb).add hc
  have hs := ne_of_gt (Real.sqrt_pos.2 hr)
  have ht := ne_of_gt (Real.sqrt_pos.2 (show 0 < 1-r by linarith))
  convert hh using 1 <;>
    first
    | rfl
    | (funext t; rfl)
    | (funext t; simp [psi, psiD, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, id] <;> ring)
    | ((try simp [psi, psiD, id]) <;> (try dsimp) <;> (try field_simp [hs,ht]) <;> ring)

theorem psiD_hasDeriv (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    HasDerivAt psiD (psiDD r) r := by
  have ha := Real.hasDerivAt_sqrt (ne_of_gt hr)
  have hb := (one_sub_hasDeriv r).sqrt (show 1-r ≠ 0 by linarith)
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have ht : 0 < Real.sqrt (1-r) := Real.sqrt_pos.2 (by linarith)
  have h1 := (hasDerivAt_const r (1:ℝ)).div ha (ne_of_gt hs)
  have h2 := (hasDerivAt_const r (1:ℝ)).div (hb.const_mul 2)
    (show 2*Real.sqrt (1-r) ≠ 0 by positivity)
  have hh := (h1.sub h2).add (b1_hasDeriv r hr.le hr')
  convert hh using 1 <;>
    first
    | rfl
    | (funext t; rfl)
    | (funext t; simp [psiD, psiDD, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, id] <;> ring)
    | ((try simp [psiD, psiDD, id]) <;> (try dsimp) <;> (try field_simp [ne_of_gt hs, ne_of_gt ht]) <;> ring)

private theorem inv_cube_lower (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    (1:ℝ) ≤ 1/s^3 := by
  apply (le_div_iff₀ (pow_pos hs 3)).2
  have h1 := mul_nonneg hs.le (sub_nonneg.mpr hs1)
  have h2 := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs1)
  nlinarith only [h1,h2,hs1]

theorem psiDD_neg (r : ℝ) (hr : 0 < r) (hr' : r < 1) : psiDD r < 0 := by
  have hs := Real.sqrt_pos.2 hr
  have ht := Real.sqrt_pos.2 (show 0 < 1-r by linarith)
  have hs1 : Real.sqrt r ≤ 1 := by simpa using Real.sqrt_le_sqrt hr'.le
  have ht1 : Real.sqrt (1-r) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1-r ≤ 1 by linarith)
  have ha := inv_cube_lower _ hs hs1
  have hb := inv_cube_lower _ ht ht1
  have hc := b2_le_third r hr.le hr'
  unfold psiDD
  rw [show (1:ℝ)/(2*(Real.sqrt r)^3) = (1/(Real.sqrt r)^3)/2 by field_simp [ne_of_gt hs] <;> ring,
      show (1:ℝ)/(4*(Real.sqrt (1-r))^3) = (1/(Real.sqrt (1-r))^3)/4 by field_simp [ne_of_gt ht] <;> ring]
  linarith only [ha,hb,hc]

private theorem psi_continuousAt (x : ℝ) (hx : 0 ≤ x) : ContinuousAt psi x := by
  have hden : 3+x ≠ 0 := by linarith
  unfold psi f
  apply ContinuousAt.add
  · apply ContinuousAt.add
    · exact continuousAt_const.add (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
    · exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub continuousAt_id)
  · apply Real.continuous_sqrt.continuousAt.comp
    exact ((continuousAt_const.sub continuousAt_id).mul
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))).div
      (continuousAt_const.add continuousAt_id) hden

theorem psi_continuousOn : ContinuousOn psi (Icc (0:ℝ) 1) := by
  intro x hx
  exact (psi_continuousAt x hx.1).continuousWithinAt

theorem psiD_strictAnti : StrictAntiOn psiD (Ioo (0:ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · intro r hr
    exact (psiD_hasDeriv r hr.1 hr.2).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    rw [(psiD_hasDeriv r hr.1 hr.2).deriv]
    exact psiDD_neg r hr.1 hr.2

theorem psi_strictConcave : StrictConcaveOn ℝ (Icc (0:ℝ) 1) psi := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1) psi_continuousOn
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(psi_hasDeriv x hx.1 hx.2).deriv, (psi_hasDeriv y hy.1 hy.2).deriv]
  exact psiD_strictAnti hx hy hxy

private theorem sqrt_lt_of_sq (x q : ℝ) (hx : 0 ≤ x) (hq : 0 < q) (h : x < q^2) :
    Real.sqrt x < q := by
  by_contra! hn
  have hp := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ Real.sqrt x+q by positivity)
  nlinarith only [hp, Real.sq_sqrt hx,h]

private theorem lt_sqrt_of_sq (x q : ℝ) (hx : 0 ≤ x) (hq : 0 ≤ q) (h : q^2 < x) :
    q < Real.sqrt x := by
  by_contra! hn
  have hp := mul_nonneg (sub_nonneg.mpr hn) (add_nonneg hq (Real.sqrt_nonneg x))
  nlinarith only [hp, Real.sq_sqrt hx,h]

theorem psiD_left_pos : 0 < psiD (2/5) := by
  have h1 := sqrt_lt_of_sq (2/5) (50/79) (by norm_num) (by norm_num) (by norm_num)
  have h2 := lt_sqrt_of_sq (3/5) (10/13) (by norm_num) (by norm_num) (by norm_num)
  have h3 := lt_sqrt_of_sq (33/85) (1610/2601) (by norm_num) (by norm_num) (by norm_num)
  have ha : (79/50:ℝ) < 1/Real.sqrt (2/5) := by
    apply (lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2/5))).2
    linarith
  have hb : 1/(2*Real.sqrt (3/5)) < (13/20:ℝ) := by
    apply (div_lt_iff₀ (show 0 < 2*Real.sqrt (3/5) by positivity)).2
    linarith
  have hc : 161/(289*Real.sqrt (33/85)) < (9/10:ℝ) := by
    apply (div_lt_iff₀ (show 0 < 289*Real.sqrt (33/85) by positivity)).2
    linarith
  have he : psiD (2/5) = 1/Real.sqrt (2/5) - 1/(2*Real.sqrt (3/5)) -
      161/(289*Real.sqrt (33/85)) := by
    unfold psiD b1 fp f
    norm_num <;> field_simp [ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2/5)),
      ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3/5)),
      ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<33/85)),
      ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<1/2)),
      ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2/7))] <;> ring
  rw [he]
  linarith only [ha,hb,hc]

theorem psiD_right_neg : psiD (1/2) < 0 := by
  have h1 := lt_sqrt_of_sq (1/2) (7/10) (by norm_num) (by norm_num) (by norm_num)
  have h2 := sqrt_lt_of_sq (2/7) (3/5) (by norm_num) (by norm_num) (by norm_num)
  have ha : 1/(2*Real.sqrt (1/2)) < (5/7:ℝ) := by
    apply (div_lt_iff₀ (show 0 < 2*Real.sqrt (1/2) by positivity)).2
    linarith
  have hb : (115/147:ℝ) < 23/(49*Real.sqrt (2/7)) := by
    apply (lt_div_iff₀ (show 0 < 49*Real.sqrt (2/7) by positivity)).2
    linarith
  have he : psiD (1/2) = 1/(2*Real.sqrt (1/2)) - 23/(49*Real.sqrt (2/7)) := by
    unfold psiD b1 fp f
    norm_num <;> field_simp [ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2/5)),
      ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3/5)),
      ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<33/85)),
      ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<1/2)),
      ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2/7))] <;> ring
  rw [he]
  linarith only [ha,hb]

/-- The full scalar maximizer statement of Lemma 4. -/
theorem unique_scalar_maximum : ∃ r : ℝ, 2/5 < r ∧ r < 1/2 ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 → psi s ≤ psi r) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 → psi s = psi r → s = r) := by
  have hc : ContinuousOn (fun x => -psiD x) (Icc (2/5:ℝ) (1/2)) := by
    intro x hx
    exact (psiD_hasDeriv x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.neg.continuousWithinAt
  have hz : (0:ℝ) ∈ Icc (-psiD (2/5)) (-psiD (1/2)) :=
    ⟨by linarith [psiD_left_pos], by linarith [psiD_right_neg]⟩
  obtain ⟨r,hr,he⟩ := (intermediate_value_Icc (by norm_num : (2/5:ℝ) ≤ 1/2) hc) hz
  have hzero : psiD r = 0 := by linarith
  have hl : 2/5 < r := by
    rcases lt_or_eq_of_le hr.1 with h|h
    · exact h
    · rw [← h] at hzero; linarith [psiD_left_pos]
  have hu : r < 1/2 := by
    rcases lt_or_eq_of_le hr.2 with h|h
    · exact h
    · rw [h] at hzero; linarith [psiD_right_neg]
  have hrI : r ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hm : IsMaxOn psi (Icc (0:ℝ) 1) r := by
    apply isMaxOn_Icc_of_deriv
    · exact psi_continuousAt 0 (by norm_num)
    · exact (psi_hasDeriv r hrI.1 hrI.2).continuousAt
    · exact psi_continuousAt 1 (by norm_num)
    · intro x hx; exact (psi_hasDeriv x hx.1 (lt_trans hx.2 hrI.2)).differentiableAt.differentiableWithinAt
    · intro x hx; exact (psi_hasDeriv x (lt_trans hrI.1 hx.1) hx.2).differentiableAt.differentiableWithinAt
    · intro x hx
      have ha := psiD_strictAnti (show x ∈ Ioo (0:ℝ) 1 from ⟨hx.1,lt_trans hx.2 hrI.2⟩) hrI hx.2
      rw [(psi_hasDeriv x hx.1 (lt_trans hx.2 hrI.2)).deriv]
      linarith
    · intro x hx
      have ha := psiD_strictAnti hrI (show x ∈ Ioo (0:ℝ) 1 from ⟨lt_trans hrI.1 hx.1,hx.2⟩) hx.1
      rw [(psi_hasDeriv x (lt_trans hrI.1 hx.1) hx.2).deriv]
      linarith
  refine ⟨r,hl,hu,fun s hs hs' => hm ⟨hs,hs'⟩, ?_⟩
  intro s hs hs' heq
  have hsmax : IsMaxOn psi (Icc (0:ℝ) 1) s := by
    intro x hx
    rw [heq]
    exact hm hx
  exact psi_strictConcave.eq_of_isMaxOn hsmax hm ⟨hs,hs'⟩ ⟨hrI.1.le,hrI.2.le⟩

#print axioms b2_le_third
#print axioms psi_strictConcave
#print axioms unique_scalar_maximum
end C53Calculus
