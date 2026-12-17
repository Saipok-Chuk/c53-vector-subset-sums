import C53Radial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Calculus-free ordered-triple variation at fixed p=abc. These statements
prove the strict increase of a+b+c and the monotonicity of the two outside
squared lengths. They also construct the b²=p crossing and establish the
first saturation assertion for the scalar optimization problem. -/
noncomputable section
namespace C53OrderedCurve
open C53CrossAlgebra

private theorem sq_le {x y : ℝ} (hx : 0≤x) (h : x≤y) : x^2≤y^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤y+x by linarith)]

private theorem sq_lt {x y : ℝ} (hx : 0≤x) (h : x<y) : x^2<y^2 := by
  nlinarith only [mul_pos (sub_pos.mpr h) (show 0<y+x by linarith)]

private theorem le_of_sq {x y : ℝ} (hy : 0≤y) (h : x^2≤y^2) : x≤y := by
  by_contra! hn
  have hh := sq_lt hy hn
  linarith only [hh,h]

private theorem sqrt_eq_of_sq {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (h : x^2=y^2) : x=y :=
  le_antisymm (le_of_sq hy h.le) (le_of_sq hx h.ge)

/-- Direct monotonicity of the outside roots of the fixed-sum,
fixed-product ordered triple in squared coordinates. -/
theorem outside_roots_monotone (x y z X Y Z S P : ℝ)
    (hx : 0<x) (hxy : x≤y) (hyz : y≤z) (hX : 0<X) (hXY : X≤Y) (hYZ : Y≤Z)
    (hs : x+y+z=S) (hS : X+Y+Z=S) (hp : x*y*z=P) (hP : X*Y*Z=P)
    (hy : y<Y) : X≤x ∧ Z≤z := by
  have hY : 0<Y := hX.trans_le hXY
  have hz : 0<z := hx.trans_le (hxy.trans hyz)
  have hg1 : z^2*(S-2*z)-P≤0 := by
    rw [← hs,← hp]
    have he : z^2*(x+y+z-2*z)-x*y*z= -z*(z-x)*(z-y) := by ring
    rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by linarith)
  have hg2 : 0≤Y^2*(S-2*Y)-P := by
    rw [← hS,← hP]
    have he : Y^2*(X+Y+Z-2*Y)-X*Y*Z=Y*(Y-X)*(Z-Y) := by ring
    rw [he]
    exact mul_nonneg (mul_nonneg hY.le (sub_nonneg.mpr hXY)) (sub_nonneg.mpr hYZ)
  have hYz : Y≤z := by
    by_contra! hgt
    have h0 := mul_nonneg (show 0≤3*z-S by linarith) (show 0≤Y+z by positivity)
    have h1 := mul_pos (sub_pos.mpr hgt) (show 0<2*Y+z by positivity)
    have hc : S*(Y+z)-2*(Y^2+Y*z+z^2)<0 := by nlinarith only [h0,h1]
    have hd := mul_neg_of_pos_of_neg (sub_pos.mpr hgt) hc
    nlinarith only [hg1,hg2,hd]
  have he (t : ℝ) : Y*(t-X)*(t-Z)-Y*(t-x)*(t-z)=(Y-y)*(Y*t-x*z) := by
    have hsum := congrArg (fun u : ℝ => Y*t*u) (hs.trans hS.symm)
    nlinarith only [hsum,hp,hP]
  have hx' : X≤x := by
    have hh := he x
    have hr := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.le)
      (show Y*x-x*z≤0 by nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hYz)])
    have hl : Y*(x-X)*(x-Z)≤0 := by nlinarith only [hh,hr]
    by_contra! hn
    have h1 := mul_neg_of_pos_of_neg hY (sub_neg.mpr hn)
    have h2 := mul_pos_of_neg_of_neg h1 (show x-Z<0 by linarith)
    nlinarith only [hl,h2]
  have hz' : Z≤z := by
    have hh := he z
    have hr := mul_pos (sub_pos.mpr hy)
      (show 0<Y*z-x*z by nlinarith only [mul_pos hz (show 0<Y-x by linarith)])
    have hl : 0<Y*(z-X)*(z-Z) := by nlinarith only [hh,hr]
    by_contra! hn
    have h1 := mul_nonneg hY.le (show 0≤z-X by linarith)
    have h2 := mul_nonpos_of_nonneg_of_nonpos h1 (sub_nonpos.mpr hn.le)
    nlinarith only [hl,h2]
  exact ⟨hx',hz'⟩

private theorem middle_sum_bound (a b c p : ℝ) (hb : 0<b) (hab : a≤b) (hbc : b≤c)
    (hp : a*b*c=p) : b+p/b^2≤a+c := by
  have h := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc)
  have he : p/b^2=a*c/b := by rw [← hp]; field_simp [ne_of_gt hb] <;> ring
  rw [he]
  have hh : a*c/b≤a+c-b := (div_le_iff₀ hb).2 (by nlinarith only [h])
  linarith only [hh]

/-- At fixed p and squared-length sum, increasing the middle length strictly
increases the length sum, including the endpoints of the ordered interval. -/
theorem length_sum_strict (a b c A B C p : ℝ)
    (ha : 0<a) (hab : a≤b) (hbc : b≤c) (hA : 0<A) (hAB : A≤B) (hBC : B≤C)
    (hp : 0<p) (hprod : a*b*c=p) (hProd : A*B*C=p)
    (hs : a^2+b^2+c^2+p=4) (hS : A^2+B^2+C^2+p=4) (hbB : b<B) :
    a+b+c<A+B+C := by
  have hb : 0<b := ha.trans_le hab
  have hB : 0<B := hA.trans_le hAB
  have h1 := middle_sum_bound a b c p hb hab hbc hprod
  have h2 := middle_sum_bound A B C p hB hAB hBC hProd
  have he : p/b^2+p/B^2-2*p/(b*B)=p*(B-b)^2/(b^2*B^2) := by
    field_simp [ne_of_gt hb,ne_of_gt hB] <;> ring
  have hpos : 0<p/b^2+p/B^2-2*p/(b*B) := by
    rw [he]
    exact div_pos (mul_pos hp (sq_pos_of_pos (sub_pos.mpr hbB))) (by positivity)
  have hc : 0<a+c+A+C-(b+B+2*p/(b*B)) := by linarith only [h1,h2,hpos]
  have hac : a*c=p/b := (eq_div_iff (ne_of_gt hb)).2 (by nlinarith only [hprod])
  have hAC : A*C=p/B := (eq_div_iff (ne_of_gt hB)).2 (by nlinarith only [hProd])
  have hr : 2*(p/b-p/B)=(B-b)*(2*p/(b*B)) := by field_simp [ne_of_gt hb,ne_of_gt hB] <;> ring
  have hd : (a+c+A+C)*(A+B+C-(a+b+c))=(B-b)*(a+c+A+C-(b+B+2*p/(b*B))) := by
    nlinarith only [hs,hS,hac,hAC,hr]
  have hpos' := mul_pos (sub_pos.mpr hbB) hc
  by_contra! hn
  have hbad := mul_nonpos_of_nonneg_of_nonpos (show 0≤a+c+A+C by linarith) (sub_nonpos.mpr hn)
  nlinarith only [hbad,hd,hpos']

/-- The crossing of the two denominator branches is an actual ordered
positive triple, for every p in (0,1). -/
theorem crossing_exists (p : ℝ) (hp : 0<p) (hp1 : p<1) :
    ∃ A B C : ℝ, 0<A ∧ A≤B ∧ B≤C ∧ A*B*C=p ∧
      A^2+B^2+C^2+p=4 ∧ B^2=p ∧ C^2=2-p+Real.sqrt ((1-p)*(4-p)) := by
  let d := Real.sqrt ((1-p)*(4-p))
  let x := 2-p-d
  let z := 2-p+d
  have hd0 : 0≤d := Real.sqrt_nonneg _
  have hd2 : d^2=(1-p)*(4-p) := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hp1.le) (by linarith))
  have hxz : x*z=p := by dsimp [x,z]; nlinarith only [hd2]
  have hz : 0<z := by dsimp [z]; linarith
  have hx : 0<x := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn hz.le
    linarith only [hxz,hh,hp]
  have hdlo : 2-2*p≤d := by
    apply le_of_sq hd0
    have hh := mul_nonneg hp.le (show 0≤1-p by linarith)
    nlinarith only [hd2,hh]
  have hxp : x≤p := by dsimp [x]; linarith
  have hpz : p≤z := by dsimp [z]; linarith
  let A := Real.sqrt x
  let B := Real.sqrt p
  let C := Real.sqrt z
  have hA : 0<A := Real.sqrt_pos.2 hx
  have hB : 0<B := Real.sqrt_pos.2 hp
  have hC : 0<C := Real.sqrt_pos.2 hz
  have hA2 : A^2=x := Real.sq_sqrt hx.le
  have hB2 : B^2=p := Real.sq_sqrt hp.le
  have hC2 : C^2=z := Real.sq_sqrt hz.le
  have hab : A≤B := Real.sqrt_le_sqrt hxp
  have hbc : B≤C := Real.sqrt_le_sqrt hpz
  have hprod : A*B*C=p := by
    apply sqrt_eq_of_sq (by positivity) hp.le
    calc
      (A*B*C)^2=A^2*B^2*C^2 := by ring
      _=p*(x*z) := by rw [hA2,hB2,hC2]; ring
      _=p^2 := by rw [hxz]; ring
  have hsum : A^2+B^2+C^2+p=4 := by rw [hA2,hB2,hC2]; dsimp [x,z]; ring
  exact ⟨A,B,C,hA,hab,hbc,hprod,hsum,hB2,hC2⟩

/-- The ordered comparison supplies the missing global lower bound on D
in Lemma 5, without differentiating a fixed-p curve. -/
theorem denominator_crossing_min (a b c p : ℝ) (ha : 0<a) (hab : a≤b) (hbc : b≤c)
    (hp : 0<p) (hp1 : p<1) (hprod : a*b*c=p) (hs : a^2+b^2+c^2+p=4) :
    2-p+Real.sqrt ((1-p)*(4-p))≤max (c^2) (4-2*p-a^2) := by
  obtain ⟨A,B,C,hA,hAB,hBC,hprod',hs',hB,hC⟩ := crossing_exists p hp hp1
  have hb : 0<b := ha.trans_le hab
  have hc : 0<c := hb.trans_le hbc
  have hB0 : 0<B := hA.trans_le hAB
  have hC0 : 0<C := hB0.trans_le hBC
  have hp1' : a^2*b^2*c^2=p^2 := by rw [← hprod]; ring
  have hp2' : A^2*B^2*C^2=p^2 := by rw [← hprod']; ring
  have hsum : a^2+b^2+c^2=4-p := by linarith
  have hsum' : A^2+B^2+C^2=4-p := by linarith
  have hcross : C^2=4-2*p-A^2 := by linarith only [hs',hB]
  rcases lt_trichotomy (b^2) p with hlt|heq|hgt
  · have h := outside_roots_monotone (a^2) (b^2) (c^2) (A^2) (B^2) (C^2) (4-p) (p^2)
      (sq_pos_of_pos ha) (sq_le ha.le hab) (sq_le hb.le hbc) (sq_pos_of_pos hA)
      (sq_le hA.le hAB) (sq_le hB0.le hBC) hsum hsum' hp1' hp2' (by linarith only [hlt,hB])
    rw [← hC]
    exact h.2.trans (le_max_left _ _)
  · have hh := C53CrossAlgebra.crossing_discriminant a b c p hs heq hp hprod
    have hdiff : 0≤c^2-a^2 := by linarith only [sq_le ha.le (hab.trans hbc)]
    have hroot : (2*Real.sqrt ((1-p)*(4-p)))^2=4*(1-p)*(4-p) := by
      rw [mul_pow,Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hp1.le) (by linarith))]; ring
    have hd : c^2-a^2=2*Real.sqrt ((1-p)*(4-p)) :=
      sqrt_eq_of_sq hdiff (by positivity) (hh.trans hroot.symm)
    have he : 2-p+Real.sqrt ((1-p)*(4-p))=c^2 := by linarith only [hs,heq,hd]
    rw [he]
    exact le_max_left _ _
  · have h := outside_roots_monotone (A^2) (B^2) (C^2) (a^2) (b^2) (c^2) (4-p) (p^2)
      (sq_pos_of_pos hA) (sq_le hA.le hAB) (sq_le hB0.le hBC) (sq_pos_of_pos ha)
      (sq_le ha.le hab) (sq_le hb.le hbc) hsum' hsum hp2' hp1' (by linarith only [hgt,hB])
    rw [← hC,hcross]
    exact (show 4-2*p-A^2≤4-2*p-a^2 by linarith only [h.1]).trans (le_max_right _ _)

/-- Exact denominator identity, the numerical constraint part of Lemma 5. -/
theorem full_denominator (a b c p : ℝ) (ha : 0<a) (hab : a≤b) (hbc : b≤c)
    (hp : 0<p) (hp1 : p<1) (hprod : a*b*c=p) (hs : a^2+b^2+c^2+p=4) :
    max (max 1 (4*(1-p))) (max (c^2) (4-2*p-a^2))=max (c^2) (4-2*p-a^2) := by
  have h1 := C53CrossAlgebra.denominator_gt_one a b c p ha.le hab hbc hp1 hs
  have h2 := (C53CrossAlgebra.crossing_bound p hp hp1).trans
    (denominator_crossing_min a b c p ha hab hbc hp hp1 hprod hs)
  exact max_eq_right (max_le h1.le h2)

/-- First part of radial saturation: at fixed p, if b²<p then an actual
ordered triple with b²=p gives a strictly larger scalar objective and no
larger denominator. This is a concrete competitor, not a derivative test. -/
theorem crossing_improves (a b c p : ℝ) (ha : 0<a) (hab : a≤b) (hbc : b≤c)
    (hp : 0<p) (hp1 : p<1) (hprod : a*b*c=p) (hs : a^2+b^2+c^2+p=4) (hsmall : b^2<p) :
    ∃ A B C : ℝ, 0<A ∧ A≤B ∧ B≤C ∧ A*B*C=p ∧ A^2+B^2+C^2+p=4 ∧ B^2=p ∧
      a+b+c<A+B+C ∧ max (C^2) (4-2*p-A^2)≤max (c^2) (4-2*p-a^2) := by
  obtain ⟨A,B,C,hA,hAB,hBC,hprod',hs',hB,hC⟩ := crossing_exists p hp hp1
  have hb : 0<b := ha.trans_le hab
  have hB0 : 0<B := hA.trans_le hAB
  have hbB : b<B := by
    by_contra! hn
    have hh := sq_le hB0.le hn
    linarith only [hh,hsmall,hB]
  have hL := length_sum_strict a b c A B C p ha hab hbc hA hAB hBC hp hprod hprod' hs hs' hbB
  have hcross : 4-2*p-A^2=C^2 := by linarith only [hs',hB]
  have hD : max (C^2) (4-2*p-A^2)≤max (c^2) (4-2*p-a^2) := by
    rw [hcross,max_self,hC]
    exact denominator_crossing_min a b c p ha hab hbc hp hp1 hprod hs
  exact ⟨A,B,C,hA,hAB,hBC,hprod',hs',hB,hL,hD⟩

#print axioms outside_roots_monotone
#print axioms length_sum_strict
#print axioms crossing_exists
#print axioms full_denominator
#print axioms crossing_improves
end C53OrderedCurve
