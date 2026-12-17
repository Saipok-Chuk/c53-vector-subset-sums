import C53Lemma13Strict
import C53GraphEndgame
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Lemma 13 (the five-vertex path), final closure.
The curvature lower bound and the two contradictions follow the final
paragraphs of p5.tex. All inputs to the final exclusion are obtained from
actual_strict_path and the existing feasible-body lemmas. -/
open scoped BigOperators Matrix
noncomputable section
namespace C53Lemma13End
open C53Reduction C53Existence C53KKT C53GraphLift
open C53GraphGeometry C53GraphArcs C53ActualGraphFrames C53Lemma13Circle C53Lemma13Strict
abbrev Z := ZeroSum E3
set_option maxHeartbeats 8000000

private theorem sum5 {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    (∑ i, f i)=f 0+(f 1+(f 2+(f 3+f 4))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;> rfl

private theorem dot3 (x y : V3) : dot x y=x 0*y 0+x 1*y 1+x 2*y 2 := by
  simp only [dot,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change x 0*y 0+(x 1*y 1+x 2*y 2)=_
  ring
private theorem sq3 (x : V3) : C53GraphGeometry.sq x=x 0*x 0+x 1*x 1+x 2*x 2 := dot3 x x
private theorem symdot (x y : V3) : dot x y=dot y x := by
  simp only [dot3]
  ring
private theorem dot_add_right (x y z : V3) : dot x (y+z)=dot x y+dot x z := by
  simp only [dot3,Pi.add_apply]
  ring
private theorem dot_sub_right (x y z : V3) : dot x (y-z)=dot x y-dot x z := by
  simp only [dot3,Pi.sub_apply]
  ring
private theorem normraw (v : Z) (i : Fin 5) : C53GraphGeometry.sq (raw v i)=‖v.val i‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [C53GraphGeometry.sq,dot,raw,pow_two]

/-- Scalar form of the paper's second-variation lower bound. The angular
first derivatives coincide up to the displayed signs, and the Gram
bound on the transverse projection of W supplies the upper bound. -/
theorem curvature_bound (p q Q R2 a b ja jb jw : ℝ)
    (hp : 0<p) (hq : 0<q) (hR : 0<R2)
    (hy : p*a-q*b+Q*R2=0) (hj : p*ja-q*jb=0)
    (hW : jw=ja+jb) (hGram : jw^2≤R2^2)
    (hcurv : (b/p-jb^2/p^3)+(-a/q-ja^2/q^3)≤0) :
    0≤R2-Q*(p+q) := by
  let z := jb/p
  have hb : jb=p*z := by
    dsimp [z]
    field_simp [hp.ne'] <;> ring
  have ha : ja=q*z := by
    have he : p*(ja-q*z)=0 := by linear_combination hj+q*hb
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp.ne')
  have hterm1 : p*q*(b/p-jb^2/p^3)=q*b-q*z^2 := by
    rw [hb]
    field_simp [hp.ne'] <;> ring
  have hterm2 : p*q*(-a/q-ja^2/q^3)= -p*a-p*z^2 := by
    rw [ha]
    field_simp [hq.ne'] <;> ring
  have hnon := mul_nonpos_of_nonneg_of_nonpos (mul_pos hp hq).le hcurv
  rw [mul_add,hterm1,hterm2] at hnon
  have hineq : Q*R2≤(p+q)*z^2 := by nlinarith only [hy,hnon]
  have hmul := mul_le_mul_of_nonneg_right hineq (add_pos hp hq).le
  have hGram' : (p+q)*z^2*(p+q)≤R2^2 := by
    calc
      _ = jw^2 := by rw [hW,ha,hb]; ring
      _ ≤ _ := hGram
  have hprod : (Q*(p+q))*R2≤R2*R2 := by
    nlinarith only [hmul,hGram']
  by_contra! hn
  have he := mul_pos (neg_pos.mpr hn) hR
  nlinarith only [he,hprod]

/-- Actual D₀ ≥ 0, using the same normalized kernel and circle as Stage 03a. -/
theorem actual_curvature_bound (v : Z) (d : StrictPath v)
    (hp : 0<‖v.val 1‖) (hq : 0<‖v.val 3‖) (hh : 0<‖v.val 2‖) :
    0≤1-‖v.val 2‖^2/4-d.Q*(‖v.val 1‖+‖v.val 3‖) := by
  let h := ‖v.val 2‖
  let R2 := 1-h^2/4
  let W := d.A+d.B
  have ht1 : h^2<1 := by
    have he := mul_pos (sub_pos.mpr d.center_strict) (show 0<1+h by positivity)
    nlinarith only [he]
  have hR : 0<R2 := by dsimp [R2]; linarith only [ht1]
  have hy := d.kernel_dot d.y
  rw [symdot d.A d.y,symdot d.B d.y,symdot d.c d.y,d.orth,
    show dot d.y d.y=R2 from d.radius] at hy
  have hy' : ‖v.val 1‖*dot d.y d.A-‖v.val 3‖*dot d.y d.B+d.Q*R2=0 := by
    simpa only [mul_zero,add_zero] using hy
  have hj := d.kernel_dot d.j
  rw [symdot d.A d.j,symdot d.B d.j,symdot d.c d.j,d.j_orth,d.j_y] at hj
  have hj' : ‖v.val 1‖*dot d.j d.A-‖v.val 3‖*dot d.j d.B=0 := by
    simpa only [mul_zero,add_zero] using hj
  have hGram := (quarter_turn d.c d.y W h hh d.axis d.orth).2.2.2
  dsimp only [W] at hGram
  rw [← d.quarter,d.radius,d.sqW,d.cW] at hGram
  change (dot d.j W)^2=R2*(1-(h^2/2)^2/h^2)-(dot d.y W)^2 at hGram
  have hproj : 1-(h^2/2)^2/h^2=R2 := by
    dsimp [R2]
    field_simp [hh.ne'] <;> ring
  rw [hproj] at hGram
  have hGram' : (dot d.j W)^2≤R2^2 := by
    nlinarith only [hGram,sq_nonneg (dot d.y W)]
  exact curvature_bound _ _ d.Q R2 _ _ _ _ _ hp hq hR hy' hj'
    (dot_add_right d.j d.A d.B) hGram' d.curv

/-- The strict numerical denominator bound in the asymmetric case. -/
private theorem denominator_bound (r s : ℝ) (hr : 11/20<r) (hs : 11/20<s) :
    1331/4000<r*s*(r+s) := by
  have hrp : 0<r := by linarith only [hr]
  have hsp : 0<s := by linarith only [hs]
  have hrs : (11/10:ℝ)<r+s := by linarith only [hr,hs]
  calc
    (1331/4000:ℝ) = (11/20)*(11/20)*(11/10) := by norm_num
    _ < r*(11/20)*(11/10) := by
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hr (by norm_num)) (by norm_num)
    _ < r*s*(11/10) := by
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs hrp) (by norm_num)
    _ < r*s*(r+s) := mul_lt_mul_of_pos_left hrs (mul_pos hrp hsp)

/-- The paper's asymmetric branch. All numerical bounds are derived here,
then the already verified scalar endgame eliminates m/e. -/
theorem asymmetric (r p h q s Q : ℝ)
    (hr : 0<r) (hp : 0<p) (hh : 0<h) (hq : 0<q) (hs : 0<s)
    (hr1 : r≤1) (hh1 : h<1) (hs1 : s≤1)
    (hpr : p<r) (hqs : q<s)
    (hslack : r^2+h^2+s^2=2) (htl : (2:ℝ)/3<h^2)
    (hF : (73:ℝ)/20<r+p+h+q+s)
    (hQp : p<Q) (hQq : q<Q) (hQL : Q<p+q)
    (hD : 0≤1-h^2/4-Q*(p+q)) (he : s^2-r^2≠0)
    (hdiff : 4*p*q*Q*(s^2-r^2)/(r*s*(r+s))=
      (3*(p+q)-2*Q)*(p-q)+(s^2-r^2)*(p+q)^2/h^2)
    (hcompat : 4*(p-q)*(1-h^2/4-Q*(p+q))=(s^2-r^2)*(3*(p+q)-2*Q)) : False := by
  let L := p+q
  let R2 := 1-h^2/4
  let D0 := R2-Q*L
  let C := 3*L-2*Q
  let e := s^2-r^2
  let m := p-q
  have hL : 0<L := add_pos hp hq
  have hQ : 0<Q := hp.trans hQp
  have hC : 0<C := by dsimp [C,L]; linarith only [hQL,hp,hq]
  change 0≤D0 at hD
  change e≠0 at he
  change 4*m*D0=e*C at hcompat
  have hDpos : 0<D0 := by
    by_contra! hn
    have hz : D0=0 := le_antisymm hn hD
    rw [hz,mul_zero] at hcompat
    exact (mul_ne_zero he hC.ne') hcompat.symm
  have hS : 1331/4000<r*s*(r+s) := by
    rcases lt_or_gt_of_ne he with en | ep
    · have hm : m<0 := by
        have hc := mul_neg_of_neg_of_pos en hC
        by_contra! hn
        have hd : 0≤4*m*D0 := mul_nonneg (mul_nonneg (by norm_num) hn) hD
        linarith only [hcompat,hc,hd]
      have hsr : s<r := by
        by_contra! hn
        have hprod := mul_nonneg (sub_nonneg.mpr hn) (show 0≤s+r by positivity)
        dsimp [e] at en
        nlinarith only [hprod,en]
      have hs0 : 11/20<s := by dsimp [m] at hm; linarith only [hF,hm,hqs,hr1,hh1]
      exact denominator_bound r s (hs0.trans hsr) hs0
    · have hm : 0<m := by
        have hc := mul_pos ep hC
        by_contra! hn
        have hd := mul_nonpos_of_nonpos_of_nonneg (show 4*m≤0 by linarith only [hn]) hD
        linarith only [hcompat,hc,hd]
      have hrs : r<s := by
        by_contra! hn
        have hprod := mul_nonneg (sub_nonneg.mpr hn) (show 0≤r+s by positivity)
        dsimp [e] at ep
        nlinarith only [hprod,ep]
      have hr0 : 11/20<r := by dsimp [m] at hm; linarith only [hF,hm,hpr,hs1,hh1]
      exact denominator_bound r s hr0 (hr0.trans hrs)
  have hsum2 : (r+s+h)^2≤6 := by
    nlinarith only [hslack,sq_nonneg (r-s),sq_nonneg (r-h),sq_nonneg (s-h)]
  have hsum : r+s+h<49/20 := by
    by_contra! hn
    have he' := mul_nonneg (sub_nonneg.mpr hn) (show 0≤r+s+h+49/20 by positivity)
    nlinarith only [hsum2,he']
  have hLlower : (6:ℝ)/5<L := by dsimp [L]; linarith only [hF,hsum]
  have hRupper : R2<5/6 := by dsimp [R2]; linarith only [htl]
  have hQLhalf : L/2<Q := by dsimp [L]; linarith only [hQp,hQq]
  have hQLower : (18:ℝ)/25<Q*L := by
    have h1 := mul_lt_mul_of_pos_right hQLhalf hL
    have h2 := mul_pos (sub_pos.mpr hLlower) (show 0<L+6/5 by positivity)
    nlinarith only [h1,h2]
  have hDupper : D0<17/150 := by dsimp [D0]; linarith only [hRupper,hQLower]
  have hQupper : Q<1 := by
    have hQLbound : Q*L≤R2 := by dsimp [D0] at hD; linarith only [hD]
    by_contra! hn
    have hprod := mul_le_mul_of_nonneg_right hn hL.le
    nlinarith only [hprod,hQLbound,hRupper,hLlower]
  have ht1 : h^2<1 := by
    have hprod := mul_pos (sub_pos.mpr hh1) (show 0<1+h by positivity)
    nlinarith only [hprod]
  have hCL : 1<C/L := by
    apply (lt_div_iff₀ hL).2
    dsimp [C,L]
    linarith only [hQL]
  have hA : 4*p*q/L^2≤1 := by
    apply (div_le_iff₀ (pow_pos hL 2)).2
    dsimp [L]
    nlinarith only [sq_nonneg (p-q)]
  exact C53GraphEndgame.path_asymmetric_end p q Q (r*s*(r+s)) L C D0 (h^2) e m
    hS hL hDpos hDupper (pow_pos hh 2) ht1 he hQ hQupper hCL hA hcompat hdiff

/-- The paper's symmetric squared comparison, expressed using k=R√C.
This avoids introducing two square roots: k>0, k²=R²C already imply
that k is the positive product of those roots. -/
theorem symmetric_scalar (t p Q k : ℝ)
    (htl : (2:ℝ)/3<t) (ht1 : t<1) (hp : 0<p) (hQ : 0<Q)
    (hQR : Q*(1-t/4)=p*k)
    (hkk : k^2=(1-t/4)*(3-2*t))
    (hp2 : p^2=2-3*t/4-k)
    (hD : 0≤1-t/4-Q*(p+p)) : False := by
  let R2 := 1-t/4
  let A0 := 4-3*t/2
  let B0 := 7-17*t/4
  let P := t^3-140*t^2+240*t-64
  have ht : 0<t := by linarith only [htl]
  have hR : 0<R2 := by dsimp [R2]; linarith only [ht1]
  have hA : 0<A0 := by dsimp [A0]; linarith only [ht1]
  have hB : 0<B0 := by dsimp [B0]; linarith only [ht1]
  change Q*R2=p*k at hQR
  have hk : 0<k := by
    by_contra! hn
    have he := mul_nonpos_of_nonneg_of_nonpos hp.le hn
    linarith only [he,hQR,mul_pos hQ hR]
  have hP : 0<P := by
    dsimp [P]
    nlinarith only [mul_pos ht (sub_pos.mpr ht1),pow_nonneg ht.le 3,htl]
  have hsqcomp : (A0*k)^2-(R2*B0)^2=R2*P/64 := by
    calc
      _ = A0^2*k^2-(R2*B0)^2 := by ring
      _ = _ := by rw [hkk]; dsimp [A0,B0,R2,P]; ring
  have hcomp : R2*B0<A0*k := by
    by_contra! hn
    have hsum : 0≤R2*B0+A0*k := by positivity
    have he := mul_nonneg (sub_nonneg.mpr hn) hsum
    nlinarith only [hsqcomp,he,mul_pos hR hP]
  have hrelation : R2*(2*Q*p-R2)=A0*k-R2*B0 := by
    dsimp [R2,A0,B0] at hQR ⊢
    linear_combination 2*p*hQR+2*k*hp2-2*hkk
  have hbad : R2*(2*Q*p-R2)≤0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hR.le
    change 0≤R2-Q*(p+p) at hD
    linarith only [hD]
  linarith only [hbad,hrelation,hcomp]

/-- The symmetric geometry from the original strict-center frame. No
second kernel vector or new maximality hypothesis is used. -/
theorem actual_symmetric (v : Z) (d : StrictPath v)
    (hp : 0<‖v.val 1‖) (hh : 0<‖v.val 2‖)
    (hslack : ‖v.val 0‖^2+‖v.val 2‖^2+‖v.val 4‖^2=2)
    (hD : 0≤1-‖v.val 2‖^2/4-d.Q*(‖v.val 1‖+‖v.val 3‖))
    (he : ‖v.val 4‖^2-‖v.val 0‖^2=0) : False := by
  let r := ‖v.val 0‖
  let s := ‖v.val 4‖
  let p := ‖v.val 1‖
  let q := ‖v.val 3‖
  let h := ‖v.val 2‖
  let t := h^2
  let R2 := 1-t/4
  let Q := d.Q
  let k := 2*dot d.y d.B
  let V := d.A-d.B
  change s^2-r^2=0 at he
  change r^2+t+s^2=2 at hslack
  have hQ : 0<Q := hp.trans d.Qp
  have hCpos : 0<3*(p+q)-2*Q := by
    have hQL : Q<p+q := d.QL
    have hq : 0≤q := norm_nonneg _
    linarith only [hQL,hp,hq]
  have hd := d.diff_eq
  change 4*p*q*Q*(s^2-r^2)/(r*s*(r+s))=(3*(p+q)-2*Q)*(p-q)+(s^2-r^2)*(p+q)^2/t at hd
  rw [he] at hd
  simp only [mul_zero,zero_mul,zero_div,add_zero] at hd
  have hpq : p=q := sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hCpos.ne')
  have hyW := d.yW
  change dot d.y (d.A+d.B)=(s^2-r^2)/4-(p-q)*(p+q)/2 at hyW
  rw [he,← hpq] at hyW
  simp only [sub_self,zero_div,zero_mul,sub_zero,dot_add_right] at hyW
  have hyA : dot d.y d.A= -dot d.y d.B := by linarith only [hyW]
  have hcV : dot d.c V=0 := by
    dsimp [V]
    rw [dot_sub_right,d.cA,d.cB]
    change (1-r^2)/2-(1-s^2)/2=0
    linarith only [he]
  have hyV : dot d.y V= -k := by
    dsimp [V,k]
    rw [dot_sub_right,hyA]
    ring
  have hC : C53GraphGeometry.sq V=3-2*t := by
    have hA : C53GraphGeometry.sq d.A=R2-(1-r^2)/2 := d.sqA
    have hB : C53GraphGeometry.sq d.B=R2-(1-s^2)/2 := d.sqB
    have hW := d.sqW
    have he' : C53GraphGeometry.sq V=2*C53GraphGeometry.sq d.A+2*C53GraphGeometry.sq d.B-1 := by
      dsimp [V]
      simp only [sq3,Pi.sub_apply,Pi.add_apply] at hW ⊢
      linear_combination -hW
    rw [he',hA,hB]
    dsimp [R2]
    linarith only [hslack]
  have hy := d.kernel_dot d.y
  change p*dot d.A d.y-q*dot d.B d.y+Q*dot d.y d.y+
    (d.ξ 2-(d.ξ 0+d.ξ 4)/2)*dot d.c d.y=0 at hy
  rw [← hpq,symdot d.A d.y,symdot d.B d.y,symdot d.c d.y,d.orth,
    show dot d.y d.y=R2 from d.radius,hyA] at hy
  have hQR : Q*R2=p*k := by
    dsimp [k]
    linear_combination hy
  have hV := d.kernel_dot V
  change p*dot d.A V-q*dot d.B V+Q*dot d.y V+
    (d.ξ 2-(d.ξ 0+d.ξ 4)/2)*dot d.c V=0 at hV
  rw [← hpq,hyV,hcV] at hV
  have hdiffV : dot d.A V-dot d.B V=C53GraphGeometry.sq V := by
    dsimp [V]
    simp only [dot3,sq3,Pi.sub_apply]
    ring
  have hCV : p*(3-2*t)=Q*k := by
    calc
      _ = p*C53GraphGeometry.sq V := by rw [hC]
      _ = _ := by rw [← hdiffV]; linear_combination hV
  have hkk : k^2=R2*(3-2*t) := by
    have hz : p*(k^2-R2*(3-2*t))=0 := by linear_combination -k*hQR-R2*hCV
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp.ne')
  have hlen := normraw v 1
  rw [d.frame] at hlen
  change C53GraphGeometry.sq (d.y-d.B)=p^2 at hlen
  have hlen' : p^2=C53GraphGeometry.sq d.y+C53GraphGeometry.sq d.B-k := by
    dsimp [k]
    simp only [sq3,dot3,Pi.sub_apply] at hlen ⊢
    linear_combination -hlen
  have hp2 : p^2=2-3*t/4-k := by
    rw [show C53GraphGeometry.sq d.y=R2 from d.radius,
      show C53GraphGeometry.sq d.B=R2-(1-s^2)/2 from d.sqB] at hlen'
    dsimp [R2] at hlen'
    linarith only [hlen',hslack,he]
  have ht1 : t<1 := by
    dsimp [t]
    have hh1 : h<1 := d.center_strict
    have he' := mul_pos (sub_pos.mpr hh1) (show 0<1+h by positivity)
    nlinarith only [he']
  change 0≤R2-Q*(p+q) at hD
  rw [← hpq] at hD
  exact symmetric_scalar t p Q k d.t_lower ht1 hp hQ hQR hkk hp2 hD

/-- Lemma 13 of the manuscript: no actual global maximizer has the
labeled five-vertex path as its inactive graph. -/
theorem exclude_path (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=path) : False := by
  obtain ⟨d⟩ := actual_strict_path v hm hg
  have hpall := C53FeasibleFamily.positive_at_maximum v.val hm
  obtain ⟨_,hslack,_,_⟩ := C53ExactGraphInputs.path_slack v hm hg
  change ‖v.val 0‖^2+‖v.val 2‖^2+‖v.val 4‖^2=2 at hslack
  have hD := actual_curvature_bound v d (hpall 1) (hpall 3) (hpall 2)
  by_cases he : ‖v.val 4‖^2-‖v.val 0‖^2=0
  · exact actual_symmetric v d (hpall 1) (hpall 2) hslack hD he
  · have hF := C53FeasibleFamily.actual_threshold v.val hm
    rw [lengthSum,sum5] at hF
    have hF' : (73:ℝ)/20<‖v.val 0‖+‖v.val 1‖+‖v.val 2‖+‖v.val 3‖+‖v.val 4‖ := by
      linarith only [hF]
    exact asymmetric _ _ _ _ _ d.Q (hpall 0) (hpall 1) (hpall 2) (hpall 3) (hpall 4)
      (hm.1.2.1 0) d.center_strict (hm.1.2.1 4) d.p_lt_r d.q_lt_s hslack d.t_lower hF'
      d.Qp d.Qq d.QL hD he d.diff_eq d.compat_eq

#print axioms curvature_bound
#print axioms actual_curvature_bound
#print axioms asymmetric
#print axioms symmetric_scalar
#print axioms actual_symmetric
#print axioms exclude_path
end C53Lemma13End
