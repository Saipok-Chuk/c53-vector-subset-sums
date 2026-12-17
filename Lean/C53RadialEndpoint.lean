import C53OrderedCurve
import Mathlib.Tactic.FieldSimp

/-! The repeated-largest-length branch of Lemma 6. A calculus-free
strict improvement of the stationary value replaces the derivative
calculation. Maintaining the strict radial margin along nearby triples
is the remaining topological step, not part of this inequality. -/
noncomputable section
namespace C53RadialEndpoint
open C53CrossAlgebra

/-- At b=c the constraint factors, so b²=2-a and a lies in (0,1). -/
theorem repeated_root (a b p : ℝ) (ha : 0<a) (hab : a≤b) (hp : p<1)
    (hprod : a*b*b=p) (hs : a^2+2*b^2+p=4) :
    a<1 ∧ b^2=2-a := by
  have hfactor : (2+a)*(b^2-(2-a))=0 := by nlinarith only [hprod,hs]
  have hb2 : b^2=2-a := by
    have hh := (mul_eq_zero.mp hfactor).resolve_left (by linarith : 2+a≠0)
    linarith
  have ha1 : a<1 := by
    by_contra! h
    have hb : 1≤b := h.trans hab
    have h1 := mul_nonneg (sub_nonneg.mpr hb) (show 0≤b+1 by linarith)
    have h2 : 1≤b^2 := by nlinarith only [h1]
    have he : a=1 := by linarith only [h,hb2,h2]
    have hp' : p=1 := by rw [he] at hb2 hprod; nlinarith only [hb2,hprod]
    linarith
  exact ⟨ha1,hb2⟩

def stationarySq (a : ℝ) : ℝ := 4+a/(2-a)+4/a+4/Real.sqrt (2-a)

/-- Direct comparison, without differentiation: each increasing term
has slope strictly less than 2, while 4/a decreases with magnitude
strictly greater than 4 on (0,1). -/
theorem stationarySq_strictAnti (x y : ℝ) (hx : 0<x) (hxy : x<y) (hy : y<1) :
    stationarySq y<stationarySq x := by
  have hy0 : 0<y := hx.trans hxy
  have hx2 : 1<2-x := by linarith
  have hy2 : 1<2-y := by linarith
  have hX : 1<Real.sqrt (2-x) := by
    have hs := Real.sq_sqrt (show 0≤2-x by linarith)
    by_contra! h
    have hn := mul_nonneg (sub_nonneg.mpr h) (show 0≤1+Real.sqrt (2-x) by positivity)
    nlinarith only [hn,hs,hx2]
  have hY : 1<Real.sqrt (2-y) := by
    have hs := Real.sq_sqrt (show 0≤2-y by linarith)
    by_contra! h
    have hn := mul_nonneg (sub_nonneg.mpr h) (show 0≤1+Real.sqrt (2-y) by positivity)
    nlinarith only [hn,hs,hy2]
  have h1 : y/(2-y)-x/(2-x)=2*(y-x)/((2-y)*(2-x)) := by
    field_simp [show 2-y≠0 by linarith,show 2-x≠0 by linarith] <;> ring
  have hD : 1<(2-y)*(2-x) := by
    have h := mul_pos (show 0<2-y by linarith) (show 0<2-x-1 by linarith)
    nlinarith only [h,hy2]
  have h1lt : y/(2-y)-x/(2-x)<2*(y-x) := by
    rw [h1]
    apply (div_lt_iff₀ (show 0<(2-y)*(2-x) by linarith)).2
    have hh := mul_pos (show 0<2*(y-x) by linarith) (sub_pos.mpr hD)
    nlinarith only [hh]
  have h2 : 4/x-4/y=4*(y-x)/(x*y) := by field_simp [hx.ne',hy0.ne'] <;> ring
  have hxy1 : x*y<1 := by
    have h := mul_pos hx (sub_pos.mpr hy)
    nlinarith only [h,hxy,hy]
  have h2lt : 4*(y-x)<4/x-4/y := by
    rw [h2]
    apply (lt_div_iff₀ (mul_pos hx hy0)).2
    have hh := mul_pos (show 0<4*(y-x) by linarith) (sub_pos.mpr hxy1)
    nlinarith only [hh]
  let X := Real.sqrt (2-x)
  let Y := Real.sqrt (2-y)
  have hxx : X^2=2-x := Real.sq_sqrt (by linarith)
  have hyy : Y^2=2-y := Real.sq_sqrt (by linarith)
  have hX' : 1<X := hX
  have hY' : 1<Y := hY
  have hsum : 0<X+Y := by linarith
  have hdiff : X-Y=(y-x)/(X+Y) := (eq_div_iff hsum.ne').2 (by nlinarith only [hxx,hyy])
  have h3 : 4/Y-4/X=4*(y-x)/(X*Y*(X+Y)) := by
    calc
      _ = 4*(X-Y)/(X*Y) := by field_simp [show X≠0 by linarith,show Y≠0 by linarith] <;> ring
      _ = _ := by rw [hdiff]; field_simp [show X≠0 by linarith,show Y≠0 by linarith,hsum.ne'] <;> ring
  have hXY : 1<X*Y := by
    have h := mul_pos (show 0<X by linarith) (show 0<Y-1 by linarith)
    nlinarith only [h,hX']
  have hden : 2<X*Y*(X+Y) := by
    have h := mul_pos (sub_pos.mpr hXY) hsum
    nlinarith only [h,hX',hY']
  have h3lt : 4/Y-4/X<2*(y-x) := by
    rw [h3]
    apply (div_lt_iff₀ (show 0<X*Y*(X+Y) by linarith)).2
    have h := mul_pos (show 0<2*(y-x) by linarith) (show 0<X*Y*(X+Y)-2 by linarith)
    nlinarith only [h]
  change 4+y/(2-y)+4/y+4/Y<4+x/(2-x)+4/x+4/X
  linarith only [h1lt,h2lt,h3lt]

/-- The exact stationary squared value on the repeated-root branch. -/
theorem stationarySq_formula (a b p : ℝ) (ha : 0<a) (hb : 0<b)
    (hp : 0<p) (hb2 : b^2=2-a) (hprod : p=a*b*b) :
    4+(a+2*b)^2/p=stationarySq a := by
  have hroot : Real.sqrt (2-a)=b := by rw [← hb2,Real.sqrt_sq_eq_abs,abs_of_pos hb]
  unfold stationarySq
  rw [hroot,hprod,← hb2]
  field_simp [ha.ne',hb.ne'] <;> ring

#print axioms repeated_root
#print axioms stationarySq_strictAnti
#print axioms stationarySq_formula
end C53RadialEndpoint
