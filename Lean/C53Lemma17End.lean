import C53Lemma17Strict
import C53GraphEndgame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Final closure of manuscript Lemma 17 (bull.tex). -/
open scoped BigOperators
noncomputable section
namespace C53Lemma17End
open C53Reduction C53Existence C53KKT C53GraphLift
open C53GraphGeometry C53ActualGraphFrames C53Lemma17Strict
abbrev Z := ZeroSum E3
set_option maxHeartbeats 12000000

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

theorem curvature_bound (p q Q R2 a b ja jb jw : ℝ)
    (hp : 0<p) (hq : 0<q) (hR : 0<R2)
    (hy : p*a-q*b+Q*R2=0) (hj : p*ja-q*jb=0)
    (hW : jw=ja+jb) (W2 : ℝ) (hGram : jw^2≤R2*W2)
    (hcurv : (b/p-jb^2/p^3)+(-a/q-ja^2/q^3)≤0) :
    0≤W2-Q*(p+q) := by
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
  have hGram' : (p+q)*z^2*(p+q)≤R2*W2 := by
    calc
      _ = jw^2 := by rw [hW,ha,hb]; ring
      _ ≤ _ := hGram
  have hprod : (Q*(p+q))*R2≤R2*W2 := by
    nlinarith only [hmul,hGram']
  by_contra! hn
  have he := mul_pos (neg_pos.mpr hn) hR
  nlinarith only [he,hprod]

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

/-- Competition bounds, using rational tangent bounds to avoid square roots. -/
theorem competition (p q h r s ε : ℝ)
    (hp : 0<p) (hq : 0<q) (hh : 0<h) (hr : 0<r) (hs : 0<s)
    (hε : 0<ε) (hc : h^2+r^2+s^2=2+ε)
    (hpq : p^2+q^2<1-ε) (hF : 73/20<p+q+h+r+s) :
    ε<2/3 ∧ 6/5-5*ε/8<p+q := by
  have hcore : (h+r+s)^2≤6+3*ε := by
    nlinarith only [hc,sq_nonneg (h-r),sq_nonneg (h-s),sq_nonneg (r-s)]
  have hL : (p+q)^2<2-2*ε := by nlinarith only [hpq,sq_nonneg (p-q)]
  have he : ε<2/3 := by
    by_contra! hn
    have h1 := sq_nonneg (h+r+s-283/100)
    have h2 := sq_nonneg (p+q-49/60)
    nlinarith only [hcore,hL,h1,h2,hn,hF]
  have hcore' : h+r+s<49/20+5*ε/8 := by
    by_contra! hn
    have hprod := mul_nonneg (sub_nonneg.mpr hn)
      (show 0≤h+r+s+(49/20+5*ε/8) by positivity)
    nlinarith only [hcore,hprod,hε,sq_nonneg ε]
  exact ⟨he,by linarith only [hcore',hF]⟩

/-- Curvature bound from the same actual quarter turn and kernel. -/
theorem actual_curvature_bound (v : Z) (d : StrictBull v)
    (hp : 0<‖v.val 0‖) (hq : 0<‖v.val 1‖) (hh : 0<‖v.val 2‖) :
    0≤1-C53Slack.delta v.val 0 1-
      (‖v.val 2‖^2-C53Slack.delta v.val 0 1)^2/(4*‖v.val 2‖^2)-
      d.Q*(‖v.val 0‖+‖v.val 1‖) := by
  let h := ‖v.val 2‖
  let R2 := 1-h^2/4
  let ε := C53Slack.delta v.val 0 1
  let W2 := 1-ε-(h^2-ε)^2/(4*h^2)
  let W := d.A+d.B
  have ht1 : h^2<1 := by
    have he := mul_pos (sub_pos.mpr (d.strict 2)) (show 0<1+h by positivity)
    nlinarith only [he]
  have hR : 0<R2 := by dsimp [R2]; linarith only [ht1]
  have hz := d.kernel_dot d.z
  rw [symdot d.A d.z,symdot d.B d.z,symdot d.c d.z,d.orth,
    show dot d.z d.z=R2 from d.radius] at hz
  have hz' : ‖v.val 0‖*dot d.z d.A-‖v.val 1‖*dot d.z d.B+d.Q*R2=0 := by
    linear_combination hz
  have hj := d.kernel_dot d.j
  rw [symdot d.A d.j,symdot d.B d.j,symdot d.c d.j,d.j_c,d.z_j] at hj
  have hj' : ‖v.val 0‖*dot d.j d.A-‖v.val 1‖*dot d.j d.B=0 := by
    simpa only [mul_zero,zero_mul,zero_add,sub_zero] using hj
  have hGram := (C53Lemma13Circle.quarter_turn d.c d.z W h hh d.axis d.orth).2.2.2
  dsimp only [W] at hGram
  rw [← d.quarter,d.radius,d.sqW,d.cW] at hGram
  have hproj : 1-ε-((h^2-ε)/2)^2/h^2=W2 := by
    dsimp [W2]; field_simp [hh.ne'] <;> ring
  change (dot d.j W)^2=R2*(1-ε-((h^2-ε)/2)^2/h^2)-(dot d.z W)^2 at hGram
  rw [hproj] at hGram
  have hGram' : (dot d.j W)^2≤R2*W2 := by linarith only [hGram,sq_nonneg (dot d.z W)]
  change 0≤W2-d.Q*(‖v.val 0‖+‖v.val 1‖)
  exact curvature_bound _ _ d.Q R2 _ _ _ _ _ hp hq hR hz' hj'
    (dot_add_right d.j d.A d.B) W2 hGram' d.curv

/-- Polynomial certificate for the strict comparison L² > (8/5) W₂. -/
theorem W_comparison (t ε L : ℝ) (ht : 0<t) (hε : 0<ε) (he : ε<2/3)
    (htl : (2+ε)/3<t) (hL : 0<L) (hLl : 6/5-5*ε/8<L) :
    let W2 := 1-ε-(t-ε)^2/(4*t)
    (8/5)*W2<L^2 ∧ W2<5/6 := by
  dsimp only
  let T := (2+ε)/3
  let W2 := 1-ε-(t-ε)^2/(4*t)
  let g := (1-ε)*(5+4*ε)/(3*(2+ε))
  let A := 6/5-5*ε/8
  have hT : 0<T := by dsimp [T]; linarith only [hε]
  have heT : ε<T := by dsimp [T]; linarith only [he]
  have hTt : T<t := htl
  have het : ε<t := heT.trans hTt
  have hprod : ε^2<t*T := by
    calc
      ε^2 = ε*ε := by ring
      _ < t*ε := mul_lt_mul_of_pos_right het hε
      _ < t*T := mul_lt_mul_of_pos_left heT ht
  have hdiff : g-W2=(t-T)*(t*T-ε^2)/(4*t*T) := by
    dsimp [g,W2,T]
    field_simp [ht.ne',show 2+ε≠0 by positivity] <;> ring
  have hg : W2<g := by
    apply sub_pos.mp
    rw [hdiff]
    exact div_pos (mul_pos (sub_pos.mpr hTt) (sub_pos.mpr hprod)) (by positivity)
  have hpoly : 4800*(2+ε)*(A^2-(8/5)*g)=1875*ε^3+6790*ε^2-4928*ε+1024 := by
    dsimp [A,g]
    field_simp [show 2+ε≠0 by positivity] <;> ring
  have hquad : 0<6790*ε^2-4928*ε+1024 := by
    have hcert : 4*6790*(6790*ε^2-4928*ε+1024)=(13580*ε-4928)^2+3526656 := by ring
    nlinarith only [hcert,sq_nonneg (13580*ε-4928)]
  have hpolypos : 0<4800*(2+ε)*(A^2-(8/5)*g) := by
    rw [hpoly]
    linarith only [hquad,pow_pos hε 3]
  have hAg : (8/5)*g<A^2 := by
    by_contra! hn
    have hn' := mul_nonpos_of_nonneg_of_nonpos (show 0≤4800*(2+ε) by positivity)
      (sub_nonpos.mpr hn)
    linarith only [hpolypos,hn']
  have hA : 0<A := by dsimp [A]; linarith only [he]
  have hAL : A<L := hLl
  have hAL2 : A^2<L^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hAL) (add_pos hL hA)]
  have hWupper : W2<5/6 := by
    have hWexp : W2=1-t/4-ε/2-ε^2/(4*t) := by
      dsimp [W2]; field_simp [ht.ne'] <;> ring
    have hnon : 0≤ε^2/(4*t) := by positivity
    linarith only [hWexp,hnon,htl,hε]
  exact ⟨by linarith only [hg,hAg,hAL2],hWupper⟩
/-- Asymmetric branch: derive every strict bound used by the existing
scalar endgame from the actual compatibility and curvature data. -/
theorem asymmetric (p q h r s Q ε : ℝ)
    (hp : 0<p) (hq : 0<q) (hh : 0<h) (hr : 0<r) (hs : 0<s)
    (hh1 : h<1) (hr1 : r<1) (hs1 : s<1)
    (hε : 0<ε) (heps : ε<2/3) (hLl : 6/5-5*ε/8<p+q)
    (htl : (2+ε)/3<h^2) (hF : 73/20<p+q+h+r+s)
    (hpr : p<r) (hqs : q<s)
    (hQp : p<Q) (hQq : q<Q) (hQL : Q<p+q)
    (hK : 0≤1-ε-(h^2-ε)^2/(4*h^2)-Q*(p+q))
    (he : s^2-r^2≠0)
    (hcompat : 4*(p-q)*(1-ε-(h^2-ε)^2/(4*h^2)-Q*(p+q))=
       (s^2-r^2)*((3-ε/h^2)*(p+q)-2*Q))
    (hdiff : 4*p*q*Q*(s^2-r^2)/(r*s*(r+s))=
       ((3-ε/h^2)*(p+q)-2*Q)*(p-q)+(s^2-r^2)*(p+q)^2/h^2) : False := by
  let t := h^2
  let L := p+q
  let W2 := 1-ε-(t-ε)^2/(4*t)
  let K := W2-Q*L
  let C := (3-ε/t)*L-2*Q
  let e := s^2-r^2
  let m := p-q
  have ht : 0<t := pow_pos hh 2
  have ht1 : t<1 := by
    dsimp [t]
    nlinarith only [mul_pos (sub_pos.mpr hh1) (show 0<1+h by positivity)]
  have hL : 0<L := add_pos hp hq
  have hQ : 0<Q := hp.trans hQp
  have hQL' : Q<L := hQL
  have hhalf : L/2<Q := by dsimp [L]; linarith only [hQp,hQq]
  have hratio : ε/t<3/4 := by
    apply (div_lt_iff₀ ht).2
    change ε<3/4*h^2
    linarith only [heps,htl]
  have hC : 0<C := by
    have hh := mul_pos (show 0<1-ε/t by linarith only [hratio]) hL
    dsimp only [C]
    nlinarith only [hh,hQL']
  change 0≤K at hK
  change e≠0 at he
  change 4*m*K=e*C at hcompat
  change 4*p*q*Q*e/(r*s*(r+s))=C*m+e*L^2/t at hdiff
  have hKpos : 0<K := by
    by_contra! hn
    have hz : K=0 := le_antisymm hn hK
    rw [hz,mul_zero] at hcompat
    exact (mul_ne_zero he hC.ne') hcompat.symm
  have hQLW : Q*L<W2 := by
    change 0<W2-Q*L at hKpos
    linarith only [hKpos]
  obtain ⟨hWcomp,hWupper⟩ := W_comparison t ε L ht hε heps htl hL hLl
  change (8/5)*W2<L^2 at hWcomp
  change W2<5/6 at hWupper
  have hQfrac : Q<(5/8)*L := by
    by_contra! hn
    have hprod := mul_le_mul_of_nonneg_right hn hL.le
    nlinarith only [hprod,hQLW,hWcomp]
  have hKupper : K<1/6 := by
    have hprod := mul_lt_mul_of_pos_right hhalf hL
    dsimp only [K]
    nlinarith only [hprod,hWcomp,hWupper]
  have hQupper : Q<3/4 := by
    have hsq := mul_lt_mul_of_pos_right hQfrac hQ
    by_contra! hn
    have hprod := mul_nonneg (sub_nonneg.mpr hn) (show 0≤Q+3/4 by positivity)
    nlinarith only [hsq,hQLW,hWupper,hprod]
  have hCL : 1<C/L := by
    apply (lt_div_iff₀ hL).2
    have hprod := mul_pos (sub_pos.mpr hratio) hL
    dsimp only [C]
    nlinarith only [hprod,hQfrac]
  have hS : 1331/4000<r*s*(r+s) := by
    rcases lt_or_gt_of_ne he with en | ep
    · have hm : m<0 := by
        have hc := mul_neg_of_neg_of_pos en hC
        by_contra! hn
        have hd : 0≤4*m*K := mul_nonneg (mul_nonneg (by norm_num) hn) hK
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
        have hd := mul_nonpos_of_nonpos_of_nonneg (show 4*m≤0 by linarith only [hn]) hK
        linarith only [hcompat,hc,hd]
      have hrs : r<s := by
        by_contra! hn
        have hprod := mul_nonneg (sub_nonneg.mpr hn) (show 0≤r+s by positivity)
        dsimp [e] at ep
        nlinarith only [hprod,ep]
      have hr0 : 11/20<r := by dsimp [m] at hm; linarith only [hF,hm,hpr,hs1,hh1]
      exact denominator_bound r s hr0 (hr0.trans hrs)
  have hA : 4*p*q/L^2≤1 := by
    apply (div_le_iff₀ (pow_pos hL 2)).2
    dsimp [L]
    nlinarith only [sq_nonneg (p-q)]
  exact C53GraphEndgame.bull_asymmetric_end p q Q (r*s*(r+s)) L C K t e m
    hS hL hKpos hKupper ht ht1 he hQ hQupper hCL hA hcompat hdiff

/-- Symmetric branch. The equal stresses give h=2γr and the same
kernel relation gives the radius identity. -/
theorem actual_symmetric (v : Z) (d : StrictBull v)
    (hp : 0<‖v.val 0‖) (hq : 0<‖v.val 1‖) (hh : 0<‖v.val 2‖)
    (hr : 0<‖v.val 3‖) (hs : 0<‖v.val 4‖)
    (heps : C53Slack.delta v.val 0 1<2/3)
    (he : ‖v.val 4‖^2-‖v.val 3‖^2=0)
    (h34 : C53GraphGeometry.sq ((raw v 3)+(raw v 4))=1) : False := by
  let p := ‖v.val 0‖
  let q := ‖v.val 1‖
  let h := ‖v.val 2‖
  let r := ‖v.val 3‖
  let s := ‖v.val 4‖
  let ε := C53Slack.delta v.val 0 1
  let Q := d.Q
  let g := d.o.y 4
  let k := d.o.y 2
  let u := d.o.y 3
  let θ := d.o.θ
  let V := d.A-d.B
  let R2 := 1-h^2/4
  have hQ : 0<Q := hp.trans d.Qp
  have hL : 0<p+q := add_pos hp hq
  have ht : 0<h^2 := pow_pos hh 2
  have hratio : ε/h^2<3/4 := by
    apply (div_lt_iff₀ ht).2
    have htl : (2+ε)/3<h^2 := d.t_lower
    change ε<2/3 at heps
    linarith only [heps,htl]
  have hC : 0<(3-ε/h^2)*(p+q)-2*Q := by
    have hprod := mul_pos (show 0<1-ε/h^2 by linarith only [hratio]) hL
    have hQL : Q<p+q := d.QL
    nlinarith only [hprod,hQL]
  change s^2-r^2=0 at he
  have hrs : s=r := by
    have hz : (s-r)*(s+r)=0 := by linear_combination he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (add_pos hs hr).ne')
  have hd := d.diff_eq
  change 4*p*q*Q*(s^2-r^2)/(r*s*(r+s))=
      ((3-ε/h^2)*(p+q)-2*Q)*(p-q)+(s^2-r^2)*(p+q)^2/h^2 at hd
  rw [he] at hd
  simp only [mul_zero,zero_mul,zero_div,add_zero] at hd
  have hpq : p=q := sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hC.ne')
  have hv : Q*g=q := d.Qv
  have hu : Q*(1-u)=p := d.Qu
  have hug : u=1-g := by
    have hz : Q*(u-(1-g))=0 := by linear_combination hv-hu-hpq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hQ.ne')
  have hax := d.axial
  change h^2*(d.a-d.b)=(1-r^2)*p-(1-s^2)*q at hax
  rw [hrs,hpq] at hax
  simp only [sub_self] at hax
  have hab : d.a=d.b := sub_eq_zero.mp ((mul_eq_zero.mp hax).resolve_left ht.ne')
  have ha : d.a=Q*(k-u) := d.a_eq
  have hb : d.b=Q*(g-k) := d.b_eq
  have hk : k=1/2 := by
    have hz : Q*(2*k-1)=0 := by linear_combination -ha+hb+hab+Q*hug
    have hz' := (mul_eq_zero.mp hz).resolve_left hQ.ne'
    linarith only [hz']
  have hkg : k<g := d.o.order24
  have hg : 1/2<g := by linarith only [hk,hkg]
  have hrec (i : Fin 5) : 1/‖v.val i‖=θ*C53TriangleStress.f d.o.y d.o.H i := by
    simpa only [d.sigma_zero i,zero_add] using d.o.reciprocal i
  have h2 : 1/h=θ*(g-1/4) := by
    have hx := hrec 2
    rw [d.o.terms2] at hx
    change 1/h=θ*(g+k^2-k*(u+g)) at hx
    rw [hk,hug] at hx
    linear_combination hx
  have h3 : 1/r=θ*(2*g*(g-1/4)) := by
    have hx := hrec 3
    rw [d.o.terms3] at hx
    change 1/r=θ*(k+g+u^2-u*(1+k+g)) at hx
    rw [hk,hug] at hx
    linear_combination hx
  have hhr : h=2*g*r := by
    have hx : 1/r=2*g*(1/h) := by linear_combination h3-2*g*h2
    have hr0 : r ≠ 0 := hr.ne'
    have hh0 : h ≠ 0 := hh.ne'
    calc
      h = (1/r)*(r*h) := by field_simp [hr0] <;> ring
      _ = (2*g*(1/h))*(r*h) := by rw [hx]
      _ = 2*g*r := by field_simp [hh0] <;> ring
  have hcV : dot d.c V=0 := by
    dsimp only [V]
    rw [dot_sub_right,d.cA,d.cB]
    change (1-r^2)/2-(1-s^2)/2=0
    linarith only [he]
  have hV : C53GraphGeometry.sq V=4*r^2-1 := by
    have hx := normraw v 3
    have hy := normraw v 4
    rw [d.frame] at hx hy h34
    change C53GraphGeometry.sq (d.A-(1/2:ℝ) • d.c)=r^2 at hx
    change C53GraphGeometry.sq (d.B-(1/2:ℝ) • d.c)=s^2 at hy
    change C53GraphGeometry.sq ((d.A-(1/2:ℝ) • d.c)+(d.B-(1/2:ℝ) • d.c))=1 at h34
    rw [hrs] at hy
    dsimp only [V]
    simp only [sq3,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hx hy h34 ⊢
    linear_combination 2*hx+2*hy-h34
  have hpQg : p=Q*g := by linarith only [hv,hpq]
  have hlin (w : V3) : dot d.z w+g*dot V w=0 := by
    have hx := d.kernel_dot w
    change Q*dot d.z w+p*dot d.A w-q*dot d.B w-(d.a-d.b)/2*dot d.c w=0 at hx
    rw [← hpq,hpQg,hab] at hx
    simp only [sub_self] at hx
    have hVw : dot V w=dot d.A w-dot d.B w := by
      dsimp only [V]
      simp only [dot3,Pi.sub_apply]
      ring
    rw [hVw]
    have hz : Q*(dot d.z w+g*(dot d.A w-dot d.B w))=0 := by linear_combination hx
    exact (mul_eq_zero.mp hz).resolve_left hQ.ne'
  have hz := hlin d.z
  have hv' := hlin V
  rw [symdot V d.z,show dot d.z d.z=R2 from d.radius] at hz
  rw [show dot V V=4*r^2-1 from hV] at hv'
  have hrad : 1-h^2/4=g^2*(4*r^2-1) := by
    change R2=g^2*(4*r^2-1)
    linear_combination hz-g*hv'
  have hunit : h^2≤1 := by
    have h1 : h<1 := d.strict 2
    nlinarith only [mul_pos (sub_pos.mpr h1) (show 0<1+h by positivity)]
  exact C53GraphGeometry.bull_symmetric_impossible h r g hg hhr hrad hunit

/-- Lemma 17: the canonical bull inactive graph cannot occur at an
actual global maximizer. All scalar inputs are derived above. -/
theorem exclude_bull (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=bull) : False := by
  obtain ⟨d⟩ := actual_strict_bull v hm hg
  have hpall := C53FeasibleFamily.positive_at_maximum v.val hm
  let p := ‖v.val 0‖
  let q := ‖v.val 1‖
  let h := ‖v.val 2‖
  let r := ‖v.val 3‖
  let s := ‖v.val 4‖
  let ε := C53Slack.delta v.val 0 1
  have hp : 0<p := hpall 0
  have hq : 0<q := hpall 1
  have hh : 0<h := hpall 2
  have hr : 0<r := hpall 3
  have hs : 0<s := hpall 4
  have hF := C53FeasibleFamily.actual_threshold v.val hm
  rw [lengthSum,sum5] at hF
  have hF' : 73/20<p+q+h+r+s := by
    dsimp only [p,q,h,r,s]
    linarith only [hF]
  have hc : h^2+r^2+s^2=2+ε := d.core
  have hT := C53KernelClosure.strict_slack_at_maximum v hm
  have hx := (C53Slack.slack_identities v.val hm.1.1).1
  rw [C53Slack.Xsum,sum5] at hx
  change p^2+(q^2+(h^2+(r^2+s^2)))=(10-C53Slack.T v.val)/3 at hx
  have hpq : p^2+q^2<1-ε := by linarith only [hx,hc,hT]
  obtain ⟨heps,hLl⟩ := competition p q h r s ε hp hq hh hr hs d.eps_pos hc hpq hF'
  have hK := actual_curvature_bound v d hp hq hh
  by_cases he : ‖v.val 4‖^2-‖v.val 3‖^2=0
  · have h34 : C53GraphGeometry.sq (raw v 3+raw v 4)=1 := by
      have hz := C53ExactGraphInputs.slack_zero v 3 4 (by decide) (by rw [hg]; decide)
      unfold C53Slack.delta at hz
      have heq : C53GraphGeometry.sq (raw v 3+raw v 4)=‖v.val 3+v.val 4‖^2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [C53GraphGeometry.sq,dot,raw,pow_two]
      rw [heq]
      linarith only [hz]
    exact actual_symmetric v d hp hq hh hr hs heps he h34
  · obtain ⟨hpr,hqs⟩ := C53ExactGraphInputs.bull_slack v hm hg
    change r^2-p^2=ε+C53Slack.delta v.val 0 2 at hpr
    change s^2-q^2=ε+C53Slack.delta v.val 1 2 at hqs
    have h02 := C53ExactGraphInputs.slack_positive v hm.1 0 2 (by rw [hg]; decide)
    have h12 := C53ExactGraphInputs.slack_positive v hm.1 1 2 (by rw [hg]; decide)
    have hpr' : p<r := by
      by_contra! hn
      have hx := mul_nonneg (sub_nonneg.mpr hn) (show 0≤p+r by positivity)
      nlinarith only [hpr,d.eps_pos,h02,hx]
    have hqs' : q<s := by
      by_contra! hn
      have hx := mul_nonneg (sub_nonneg.mpr hn) (show 0≤q+s by positivity)
      nlinarith only [hqs,d.eps_pos,h12,hx]
    exact asymmetric p q h r s d.Q ε hp hq hh hr hs (d.strict 2) (d.strict 3) (d.strict 4)
      d.eps_pos heps hLl d.t_lower hF' hpr' hqs' d.Qp d.Qq d.QL hK he d.compat_eq d.diff_eq

#print axioms curvature_bound
#print axioms competition
#print axioms actual_curvature_bound
#print axioms W_comparison
#print axioms asymmetric
#print axioms actual_symmetric
#print axioms exclude_bull
end C53Lemma17End
