import C53CrossAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Fixed-(p,L) radial optimization from Lemma 6, with an explicit
maximizer and strict improvement to either side. This does not yet prove
the existence of the ordered-triple variations in that lemma. -/
noncomputable section
namespace C53Radial
open C53CrossAlgebra

def stationary (p L : ℝ) : ℝ := L/Real.sqrt (p*(L^2+4*p))

theorem stationary_properties (p L : ℝ) (hp : 0<p) (hL : 0<L) :
    0 < stationary p L ∧ p*(stationary p L)^2 < 1 ∧
    L*Real.sqrt (1-p*(stationary p L)^2)=2*p*stationary p L := by
  have hden : 0 < p*(L^2+4*p) := by positivity
  have hd := Real.sq_sqrt hden.le
  have hs := Real.sqrt_pos.2 hden
  have h0 : 0 < stationary p L := div_pos hL hs
  have hsq : (stationary p L)^2=L^2/(p*(L^2+4*p)) := by
    unfold stationary; rw [div_pow,hd]
  have hrel := (eq_div_iff (ne_of_gt hden)).1 hsq
  have hrel' : (L^2+4*p)*(p*(stationary p L)^2)=L^2 := by nlinarith only [hrel]
  have hlt : p*(stationary p L)^2<1 := by
    by_contra! h
    have hh := mul_nonneg (show 0≤L^2+4*p by positivity) (sub_nonneg.mpr h)
    linarith only [hrel',hh,hp]
  have hss := Real.sq_sqrt (sub_nonneg.mpr hlt.le)
  have heq := congrArg (fun x : ℝ => L^2*x) hss
  have hsqeq : (L*Real.sqrt (1-p*(stationary p L)^2))^2=(2*p*stationary p L)^2 := by
    nlinarith only [hrel',heq]
  have hfac : (L*Real.sqrt (1-p*(stationary p L)^2)-2*p*stationary p L)*
      (L*Real.sqrt (1-p*(stationary p L)^2)+2*p*stationary p L)=0 := by nlinarith only [hsqeq]
  have hpos : 0 < L*Real.sqrt (1-p*(stationary p L)^2)+2*p*stationary p L := by positivity
  rcases mul_eq_zero.mp hfac with hh|hh
  · exact ⟨h0,hlt,by linarith⟩
  · linarith

private theorem sq_lt_of_nonneg_lt {a b : ℝ} (ha : 0≤a) (hab : a<b) : a^2<b^2 := by
  have hp := mul_pos (sub_pos.mpr hab) (show 0<b+a by linarith)
  nlinarith only [hp]

private theorem root_strictAnti (p x y : ℝ) (hp : 0<p) (hx : 0≤x) (hxy : x<y)
    (hy : p*y^2≤1) : Real.sqrt (1-p*y^2)<Real.sqrt (1-p*x^2) := by
  have hsq := sq_lt_of_nonneg_lt hx hxy
  have hm := mul_pos hp (sub_pos.mpr hsq)
  have hx' : 0≤1-p*x^2 := by nlinarith only [hm,hy]
  have hy' : 0≤1-p*y^2 := by linarith
  exact (Real.sqrt_lt_sqrt_iff hy').2 (by nlinarith only [hm])

/-- Exact signed difference identity, avoiding division by a square root. -/
theorem radial_difference (p L x y : ℝ) (hx : p*x^2≤1) (hy : p*y^2≤1) :
    (radial p L y-radial p L x)*(Real.sqrt (1-p*x^2)+Real.sqrt (1-p*y^2)) =
      (y-x)*(L*(Real.sqrt (1-p*x^2)+Real.sqrt (1-p*y^2))-2*p*(x+y)) := by
  have hsx := Real.sq_sqrt (sub_nonneg.mpr hx)
  have hsy := Real.sq_sqrt (sub_nonneg.mpr hy)
  unfold radial
  nlinarith only [hsx,hsy]

/-- The positive branch of the radial objective increases strictly up to
its unconstrained stationary point. -/
theorem radial_strict_increase (p L x y : ℝ) (hp : 0<p) (hL : 0<L)
    (hx : 0≤x) (hxy : x<y) (hy : y≤stationary p L) : radial p L x<radial p L y := by
  obtain ⟨hs,hs2,he⟩ := stationary_properties p L hp hL
  have hy0 : 0<y := lt_of_le_of_lt hx hxy
  have hsq : y^2≤(stationary p L)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hy) (show 0≤stationary p L+y by positivity)
    nlinarith only [h]
  have hym := mul_le_mul_of_nonneg_left hsq hp.le
  have hy1 : p*y^2≤1 := le_trans hym hs2.le
  have hxm := mul_lt_mul_of_pos_left (sq_lt_of_nonneg_lt hx hxy) hp
  have hx1 : p*x^2≤1 := le_trans hxm.le hy1
  have hrootx := root_strictAnti p x y hp hx hxy hy1
  have hrooty : Real.sqrt (1-p*(stationary p L)^2)≤Real.sqrt (1-p*y^2) :=
    Real.sqrt_le_sqrt (by linarith only [hym])
  have hleft : 2*p*y ≤ L*Real.sqrt (1-p*y^2) := by
    have h1 := mul_le_mul_of_nonneg_left hy (show 0≤2*p by positivity)
    have h2 := mul_le_mul_of_nonneg_left hrooty hL.le
    linarith only [h1,h2,he]
  have hright : 2*p*x < L*Real.sqrt (1-p*x^2) := by
    have h1 := mul_lt_mul_of_pos_left hxy (show 0<2*p by positivity)
    have h2 := mul_lt_mul_of_pos_left hrootx hL
    linarith only [h1,h2,hleft]
  have hpos : 0 < L*(Real.sqrt (1-p*x^2)+Real.sqrt (1-p*y^2))-2*p*(x+y) := by
    linarith only [hleft,hright]
  have hd := radial_difference p L x y hx1 hy1
  have hh := mul_pos (sub_pos.mpr hxy) hpos
  have hsum : 0≤Real.sqrt (1-p*x^2)+Real.sqrt (1-p*y^2) := by positivity
  by_contra! hn
  have hbad := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hsum
  linarith only [hd,hh,hbad]

/-- The radial objective decreases strictly beyond the stationary point. -/
theorem radial_strict_decrease (p L x y : ℝ) (hp : 0<p) (hL : 0<L)
    (hx : stationary p L≤x) (hxy : x<y) (hy : p*y^2≤1) : radial p L y<radial p L x := by
  obtain ⟨hs,hs2,he⟩ := stationary_properties p L hp hL
  have hx0 : 0<x := lt_of_lt_of_le hs hx
  have hsq := sq_lt_of_nonneg_lt hx0.le hxy
  have hxm := mul_lt_mul_of_pos_left hsq hp
  have hx1 : p*x^2≤1 := le_trans hxm.le hy
  have hsq' : (stationary p L)^2≤x^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hx) (show 0≤x+stationary p L by positivity)
    nlinarith only [h]
  have hmul := mul_le_mul_of_nonneg_left hsq' hp.le
  have hrootx : Real.sqrt (1-p*x^2)≤Real.sqrt (1-p*(stationary p L)^2) :=
    Real.sqrt_le_sqrt (by linarith only [hmul])
  have hrooty := root_strictAnti p x y hp hx0.le hxy hy
  have hleft : L*Real.sqrt (1-p*x^2)≤2*p*x := by
    have h1 := mul_le_mul_of_nonneg_left hx (show 0≤2*p by positivity)
    have h2 := mul_le_mul_of_nonneg_left hrootx hL.le
    linarith only [h1,h2,he]
  have hright : L*Real.sqrt (1-p*y^2)<2*p*y := by
    have h1 := mul_lt_mul_of_pos_left hxy (show 0<2*p by positivity)
    have h2 := mul_lt_mul_of_pos_left hrooty hL
    linarith only [h1,h2,hleft]
  have hneg : L*(Real.sqrt (1-p*x^2)+Real.sqrt (1-p*y^2))-2*p*(x+y)<0 := by
    linarith only [hleft,hright]
  have hd := radial_difference p L x y hx1 hy
  have hh := mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hneg
  have hsum : 0≤Real.sqrt (1-p*x^2)+Real.sqrt (1-p*y^2) := by positivity
  by_contra! hn
  have hbad := mul_nonneg (sub_nonneg.mpr hn) hsum
  linarith only [hd,hh,hbad]

/-- Complete solution of the one-variable radial subproblem on [0,R]. -/
theorem radial_unique_max (p L R : ℝ) (hp : 0<p) (hL : 0<L) (hR : 0≤R)
    (hR' : p*R^2≤1) :
    let r := min R (stationary p L)
    (0≤r ∧ r≤R) ∧ ∀ x, 0≤x → x≤R → x≠r → radial p L x<radial p L r := by
  dsimp
  obtain ⟨hs,_,_⟩ := stationary_properties p L hp hL
  refine ⟨⟨le_min hR hs.le,min_le_left _ _⟩,?_⟩
  intro x hx hxR hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact radial_strict_increase p L x _ hp hL hx hlt (min_le_right _ _)
  · have hr : min R (stationary p L)=stationary p L := by
      rcases le_total R (stationary p L) with h|h
      · rw [min_eq_left h] at hgt; linarith
      · exact min_eq_right h
    rw [hr] at hgt ⊢
    have hsq : x^2≤R^2 := by
      have h := mul_nonneg (sub_nonneg.mpr hxR) (add_nonneg hR hx)
      nlinarith only [h]
    have hx' := (mul_le_mul_of_nonneg_left hsq hp.le).trans hR'
    exact radial_strict_decrease p L _ x hp hL le_rfl hgt hx'

#print axioms stationary_properties
#print axioms radial_unique_max
end C53Radial
