import C53Lemma13Circle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Lemma 13, Strict center: the manuscript's normalization and the two
compatibility equations (p5-diff and p5-compat). No final contradiction
or unproved curvature bound is used in this module. -/
open scoped BigOperators Matrix
noncomputable section
namespace C53Lemma13Strict
open C53Reduction C53Existence C53KKT C53GraphLift
open C53GraphGeometry C53GraphArcs C53ActualGraphFrames
open C53Lemma13Order C53Lemma13Circle C53StressInputs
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
private theorem normraw (v : Z) (i : Fin 5) : C53GraphGeometry.sq (raw v i)=‖v.val i‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [C53GraphGeometry.sq,dot,raw,pow_two]

/-- The normalization in the paper, using the same stress vector in both
reciprocal equations. The normalized coordinates are ξ=λ/ρ. -/
theorem normalize_stress (l : Fin 5 → ℝ) (τ p q : ℝ)
    (hτ : 0<τ) (hp : 0<p) (hq : 0<q)
    (o10 : l 0<l 1) (o02 : l 2<l 0) (o24 : l 4<l 2) (o43 : l 3<l 4)
    (f1 : 1/p=τ*((l 1-l 3)*(l 1-l 4)))
    (f3 : 1/q=τ*((l 3-l 0)*(l 3-l 1))) :
    ∃ ρ : ℝ, ∃ ξ : Fin 5 → ℝ,
      0<ρ ∧ ρ=(l 0-l 3)/p ∧ ρ=(l 1-l 4)/q ∧
      (∀ i, ξ i=l i/ρ) ∧ (∀ i, l i=ρ*ξ i) ∧
      ξ 0-ξ 3=p ∧ ξ 1-ξ 4=q ∧
      ξ 0<ξ 1 ∧ ξ 2<ξ 0 ∧ ξ 4<ξ 2 ∧ ξ 3<ξ 4 ∧
      τ*ρ^2*(p*q*(ξ 1-ξ 3))=1 := by
  let ρ := (l 0-l 3)/p
  let ξ : Fin 5 → ℝ := fun i => l i/ρ
  have hρ : 0<ρ := div_pos (by linarith only [o02,o24,o43]) hp
  have hQ : 0<l 1-l 3 := by linarith only [o10,o02,o24,o43]
  have g1 : τ*((l 1-l 3)*(l 1-l 4))*p=1 := by
    rw [← f1]
    field_simp [hp.ne']
  have g3 : τ*((l 3-l 0)*(l 3-l 1))*q=1 := by
    rw [← f3]
    field_simp [hq.ne']
  have he : τ*(l 1-l 3)*(p*(l 1-l 4)-q*(l 0-l 3))=0 := by
    linear_combination g1-g3
  have he' := (mul_eq_zero.mp he).resolve_left (mul_ne_zero hτ.ne' hQ.ne')
  have hρq : ρ=(l 1-l 4)/q := by
    dsimp [ρ]
    apply (eq_div_iff hq.ne').2
    field_simp [hp.ne'] <;> linear_combination -he'
  have hscale (i : Fin 5) : l i=ρ*ξ i := by
    dsimp [ξ]
    field_simp [hρ.ne'] <;> ring
  have hx03 : ξ 0-ξ 3=p := by
    dsimp only [ξ]
    rw [← sub_div]
    apply (div_eq_iff hρ.ne').2
    dsimp [ρ]
    field_simp [hp.ne'] <;> ring
  have hx14 : ξ 1-ξ 4=q := by
    dsimp only [ξ]
    rw [← sub_div]
    apply (div_eq_iff hρ.ne').2
    rw [hρq]
    field_simp [hq.ne'] <;> ring
  have hcoef : τ*ρ^2*(p*q*(ξ 1-ξ 3))=1 := by
    calc
      _ = τ*((l 1-l 3)*(l 1-l 4))*p := by
        rw [hscale 1,hscale 3,hscale 4,← hx14]
        ring
      _ = 1 := g1
  exact ⟨ρ,ξ,hρ,rfl,hρq,fun _ => rfl,hscale,hx03,hx14,
    div_lt_div_of_pos_right o10 hρ,div_lt_div_of_pos_right o02 hρ,
    div_lt_div_of_pos_right o24 hρ,div_lt_div_of_pos_right o43 hρ,hcoef⟩

/-- Pure algebra of the two reciprocal differences after normalization. -/
theorem normalized_differences (l ξ : Fin 5 → ℝ) (τ ρ p q r s h : ℝ)
    (hscl : ∀ i, l i=ρ*ξ i) (hx03 : ξ 0-ξ 3=p) (hx14 : ξ 1-ξ 4=q)
    (hcoef : τ*ρ^2*(p*q*(ξ 1-ξ 3))=1)
    (d0 : 1/r-1/h=τ*((l 0-l 3)*(l 0-l 4)-(l 2-l 3)*(l 2-l 4)))
    (d4 : 1/s-1/h=τ*((l 4-l 0)*(l 4-l 1)-(l 2-l 0)*(l 2-l 1))) :
    (1/r-1/h)*p*q*(ξ 1-ξ 3)=(ξ 0-ξ 2)*(p+(ξ 2-ξ 4)) ∧
    (1/s-1/h)*p*q*(ξ 1-ξ 3)=(ξ 2-ξ 4)*(q+(ξ 0-ξ 2)) := by
  have d0' : 1/r-1/h=τ*ρ^2*((ξ 0-ξ 2)*(p+(ξ 2-ξ 4))) := by
    rw [d0,hscl 0,hscl 2,hscl 3,hscl 4,← hx03]
    ring
  have d4' : 1/s-1/h=τ*ρ^2*((ξ 2-ξ 4)*(q+(ξ 0-ξ 2))) := by
    rw [d4,hscl 0,hscl 1,hscl 2,hscl 4,← hx14]
    ring
  constructor
  · calc
      _ = (τ*ρ^2*(p*q*(ξ 1-ξ 3)))*((ξ 0-ξ 2)*(p+(ξ 2-ξ 4))) := by rw [d0']; ring
      _ = _ := by rw [hcoef,one_mul]
  · calc
      _ = (τ*ρ^2*(p*q*(ξ 1-ξ 3)))*((ξ 2-ξ 4)*(q+(ξ 0-ξ 2))) := by rw [d4']; ring
      _ = _ := by rw [hcoef,one_mul]

/-- The axial and transverse equations are obtained from the actual
coordinate kernel, not from an independently chosen stress vector. -/
theorem kernel_in_frame (v : Z) (l ξ : Fin 5 → ℝ) (ρ p q : ℝ)
    (hk : coordMatrix v.val *ᵥ l=0) (hξ : ∀ i, ξ i=l i/ρ)
    (hp : ξ 0-ξ 3=p) (hq : ξ 1-ξ 4=q)
    (A B c y : V3) (href : raw v=pathTuple A B c y) :
    ∀ d : V3, p*dot A d-q*dot B d+(ξ 1-ξ 3)*dot y d+
      (ξ 2-(ξ 0+ξ 4)/2)*dot c d=0 := by
  have hraw (i : Fin 3) : (∑ k : Fin 5, ξ k*raw v k i)=0 := by
    have hh := congrFun hk i
    change (∑ k : Fin 5, raw v k i*l k)=0 at hh
    calc
      _ = (∑ k : Fin 5, raw v k i*l k)/ρ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        rw [hξ]
        ring
      _ = 0 := by rw [hh,zero_div]
  have hv (i : Fin 3) : p*A i-q*B i+(ξ 1-ξ 3)*y i+
      (ξ 2-(ξ 0+ξ 4)/2)*c i=0 := by
    have hh := hraw i
    rw [href,sum5] at hh
    simp [pathTuple,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at hh
    rw [← hp,← hq]
    linear_combination hh
  intro d
  simp only [dot3]
  linear_combination d 0*hv 0+d 1*hv 1+d 2*hv 2

/-- A package of the actual strict-center frame and the two compatibility
identities in the original paper. Lengths r,p,h,q,s have the paper's order.
Q, X, Y denote Q₀, A_*, B_*. U,V denote the two squared-length deficits. -/
structure StrictPath (v : Z) where
  A : V3
  B : V3
  c : V3
  y : V3
  j : V3
  ξ : Fin 5 → ℝ
  Q : ℝ
  X : ℝ
  Y : ℝ
  frame : raw v=pathTuple A B c y
  axis : C53GraphGeometry.sq c=‖v.val 2‖^2
  orth : dot y c=0
  radius : C53GraphGeometry.sq y=1-‖v.val 2‖^2/4
  quarter : j=J c y ‖v.val 2‖
  j_orth : dot j c=0
  j_y : dot y j=0
  j_sq : C53GraphGeometry.sq j=C53GraphGeometry.sq y
  cA : dot c A=(1-‖v.val 0‖^2)/2
  cB : dot c B=(1-‖v.val 4‖^2)/2
  sqA : C53GraphGeometry.sq A=1-‖v.val 2‖^2/4-(1-‖v.val 0‖^2)/2
  sqB : C53GraphGeometry.sq B=1-‖v.val 2‖^2/4-(1-‖v.val 4‖^2)/2
  sqW : C53GraphGeometry.sq (A+B)=1
  curv : (dot y B/‖v.val 1‖-(dot j B)^2/‖v.val 1‖^3)+
      (-dot y A/‖v.val 3‖-(dot j A)^2/‖v.val 3‖^3)≤0
  center_strict : ‖v.val 2‖<1
  t_lower : (2:ℝ)/3<‖v.val 2‖^2
  centered : (∑ i, ξ i)=0
  normalized03 : ξ 0-ξ 3=‖v.val 1‖
  normalized14 : ξ 1-ξ 4=‖v.val 3‖
  r_lt_h : ‖v.val 0‖<‖v.val 2‖
  s_lt_h : ‖v.val 4‖<‖v.val 2‖
  p_lt_r : ‖v.val 1‖<‖v.val 0‖
  q_lt_s : ‖v.val 3‖<‖v.val 4‖
  cW : dot c (A+B)=‖v.val 2‖^2/2
  yW : dot y (A+B)=(‖v.val 4‖^2-‖v.val 0‖^2)/4-
      (‖v.val 1‖-‖v.val 3‖)*(‖v.val 1‖+‖v.val 3‖)/2
  Q_eq : Q=ξ 1-ξ 3
  X_eq : X=ξ 0-ξ 2
  Y_eq : Y=ξ 2-ξ 4
  Qp : ‖v.val 1‖<Q
  Qq : ‖v.val 3‖<Q
  QL : Q<‖v.val 1‖+‖v.val 3‖
  XY : X+Y=‖v.val 1‖+‖v.val 3‖-Q
  kernel_dot : ∀ d : V3, ‖v.val 1‖*dot A d-‖v.val 3‖*dot B d+Q*dot y d+
      (ξ 2-(ξ 0+ξ 4)/2)*dot c d=0
  axial : ‖v.val 2‖^2*(X-Y)=(1-‖v.val 0‖^2)*‖v.val 1‖-(1-‖v.val 4‖^2)*‖v.val 3‖
  diff_eq : 4*‖v.val 1‖*‖v.val 3‖*Q*(‖v.val 4‖^2-‖v.val 0‖^2)/
      (‖v.val 0‖*‖v.val 4‖*(‖v.val 0‖+‖v.val 4‖))=
      (3*(‖v.val 1‖+‖v.val 3‖)-2*Q)*(‖v.val 1‖-‖v.val 3‖)+
      (‖v.val 4‖^2-‖v.val 0‖^2)*(‖v.val 1‖+‖v.val 3‖)^2/‖v.val 2‖^2
  compat_eq : 4*(‖v.val 1‖-‖v.val 3‖)*(1-‖v.val 2‖^2/4-Q*(‖v.val 1‖+‖v.val 3‖))=
      (‖v.val 4‖^2-‖v.val 0‖^2)*(3*(‖v.val 1‖+‖v.val 3‖)-2*Q)

/-- Actual strict-center data from the global maximizer and the labeled
path alone. This proves both displayed compatibility equations. -/
theorem actual_strict_path (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=path) : Nonempty (StrictPath v) := by
  obtain ⟨o⟩ := actual_ordered_path v hm hg
  obtain ⟨A,B,c,y,j,href,hy,hR,hj,hj2,hyj,hjc,hcA,hcB,hA,hB,hcurv⟩ := actual_circle v hm hg o
  have hstrict := strict_center v hm hg
  let r := ‖v.val 0‖
  let p := ‖v.val 1‖
  let h := ‖v.val 2‖
  let q := ‖v.val 3‖
  let s := ‖v.val 4‖
  let t := h^2
  let U := 1-r^2
  let V := 1-s^2
  let e := U-V
  let L := p+q
  let m := p-q
  let R2 := 1-t/4
  have hpall := C53FeasibleFamily.positive_at_maximum v.val hm
  have hr : 0<r := hpall 0
  have hp : 0<p := hpall 1
  have hh : 0<h := hpall 2
  have hq : 0<q := hpall 3
  have hs : 0<s := hpall 4
  have ht : 0<t := pow_pos hh 2
  have hc : c=raw v 2 := by simpa [pathTuple] using (congrFun href (2:Fin 5)).symm
  have hc2 : C53GraphGeometry.sq c=t := by rw [hc,normraw]
  rw [hc2] at hR
  change C53GraphGeometry.sq y=R2 at hR
  change dot c A=U/2 at hcA
  change dot c B=V/2 at hcB
  change C53GraphGeometry.sq A=R2-U/2 at hA
  change C53GraphGeometry.sq B=R2-V/2 at hB
  obtain ⟨_,hslack,_,_⟩ := C53ExactGraphInputs.path_slack v hm hg
  change r^2+h^2+s^2=2 at hslack
  have huv : U+V=t := by dsimp [U,V,t]; linarith only [hslack]
  have hrh : r<h := o.strict_center_left hstrict
  have hsh : s<h := o.strict_center_right hstrict
  have htl : (2:ℝ)/3<t := by
    have h1 : r^2<h^2 := by nlinarith only [mul_pos (sub_pos.mpr hrh) (add_pos hh hr)]
    have h2 : s^2<h^2 := by nlinarith only [mul_pos (sub_pos.mpr hsh) (add_pos hh hs)]
    dsimp [t]
    linarith only [hslack,h1,h2]
  have hσ (i : Fin 5) : o.σ i=0 := by
    fin_cases i
    · exact o.sigma0
    · exact o.sigma1
    · exact o.sigma_strict 2 hstrict
    · exact o.sigma3
    · exact o.sigma4
  have hφ (i : Fin 5) : 1/‖v.val i‖=o.η i+(∑ k,o.η k)+2*o.τ*(o.l i)^2 := by
    simpa only [hσ i,zero_add] using o.reciprocal i
  obtain ⟨f1,f3,d0,d4,_,_⟩ := path_reciprocals o.l o.η (fun i => 1/‖v.val i‖) o.τ o.centered
    (o.inactive_eq 0 1 (by rw [hg]; decide)) (o.inactive_eq 1 2 (by rw [hg]; decide))
    (o.inactive_eq 2 3 (by rw [hg]; decide)) (o.inactive_eq 3 4 (by rw [hg]; decide)) hφ
  change 1/p= _ at f1
  change 1/q= _ at f3
  change 1/r-1/h= _ at d0
  change 1/s-1/h= _ at d4
  obtain ⟨ρ,ξ,hρ,_,_,hξ,hscale,hx03,hx14,x10,x02,x24,x43,hcoef⟩ :=
    normalize_stress o.l o.τ p q o.tau_pos hp hq o.order10 o.order02 o.order24 o.order43 f1 f3
  have hcentered : (∑ i,ξ i)=0 := by
    calc
      _ = (∑ i,o.l i)/ρ := by simp only [hξ,Finset.sum_div]
      _ = 0 := by rw [o.centered,zero_div]
  let Q := ξ 1-ξ 3
  let X := ξ 0-ξ 2
  let Y := ξ 2-ξ 4
  let K := ξ 2-(ξ 0+ξ 4)/2
  have hQp : p<Q := by dsimp [Q]; linarith only [hx03,x10]
  have hQq : q<Q := by dsimp [Q]; linarith only [hx14,x43]
  have hXY : X+Y=L-Q := by dsimp [X,Y,L,Q]; linarith only [hx03,hx14]
  have hQL : Q<L := by dsimp [X,Y] at hXY; linarith only [hXY,x02,x24]
  have hK : K=-(X-Y)/2 := by dsimp [K,X,Y]; ring
  obtain ⟨g0,g4⟩ := normalized_differences o.l ξ o.τ ρ p q r s h hscale hx03 hx14 hcoef d0 d4
  change (1/r-1/h)*p*q*Q=X*(p+Y) at g0
  change (1/s-1/h)*p*q*Q=Y*(q+X) at g4
  have hkernel (d : V3) : p*dot A d-q*dot B d+Q*dot y d+K*dot c d=0 :=
    kernel_in_frame v o.l ξ ρ p q o.kernel hξ hx03 hx14 A B c y href d
  have hcAs : dot A c=U/2 := by
    have he : dot A c=dot c A := by simp only [dot3]; ring
    rw [he,hcA]
  have hcBs : dot B c=V/2 := by
    have he : dot B c=dot c B := by simp only [dot3]; ring
    rw [he,hcB]
  have hax := hkernel c
  rw [hcAs,hcBs,hy,show dot c c=t from hc2,hK] at hax
  have haxial : t*(X-Y)=U*p-V*q := by linear_combination -2*hax
  have hXYdiff : X-Y=m/2+e*L/(2*t) := by
    have he : t*(2*(X-Y)-m)=e*L := by
      dsimp [m,e,L]
      linear_combination 2*haxial+(p-q)*huv
    have ht2 : 2*t≠0 := by positivity
    have heq : X-Y-m/2=e*L/(2*t) := (eq_div_iff ht2).2 (by linear_combination he)
    linarith only [heq]
  have hdiff0 : (1/r-1/s)*p*q*Q=X*p-Y*q := by linear_combination g0-g4
  have hrs : 0<r+s := add_pos hr hs
  have hrec : 1/r-1/s=e/(r*s*(r+s)) := by
    dsimp [e,U,V]
    field_simp [hr.ne',hs.ne',hrs.ne'] <;> ring
  have hdiff1 : 4*p*q*Q*e/(r*s*(r+s))=4*(X*p-Y*q) := by
    calc
      _ = 4*((1/r-1/s)*p*q*Q) := by rw [hrec]; ring
      _ = _ := by rw [hdiff0]
  have hdiff : 4*p*q*Q*e/(r*s*(r+s))=(3*L-2*Q)*m+e*L^2/t := by
    rw [hdiff1]
    have he : e*L^2/t=(2*(X-Y)-m)*L := by
      calc
        _ = (e*L/(2*t))*(2*L) := by field_simp [ht.ne'] <;> ring
        _ = _ := by rw [show e*L/(2*t)=X-Y-m/2 by linarith only [hXYdiff]]; ring
    rw [he]
    dsimp [m,L] at hXY ⊢
    linear_combination 2*(p-q)*hXY
  let W := A+B
  have hW : C53GraphGeometry.sq W=1 := frame_W v hg A B c y href
  have hWsum : dot A W+dot B W=1 := by
    dsimp [W] at hW ⊢
    simp only [sq3,dot3,Pi.add_apply] at hW ⊢
    linear_combination hW
  have hWdiff : dot A W-dot B W= -e/2 := by
    dsimp [W,e]
    simp only [dot3,Pi.add_apply,sq3] at hA hB ⊢
    linear_combination hA-hB
  have hAW : dot A W=1/2-e/4 := by linarith only [hWsum,hWdiff]
  have hBW : dot B W=1/2+e/4 := by linarith only [hWsum,hWdiff]
  have hCW : dot c W=t/2 := by
    dsimp [W]
    simp only [dot3,Pi.add_apply] at hcA hcB ⊢
    linear_combination hcA+hcB+huv/2
  have hlen1 : p^2=C53GraphGeometry.sq y+C53GraphGeometry.sq B-2*dot y B := by
    have he := normraw v 1
    rw [href] at he
    change C53GraphGeometry.sq (y-B)=p^2 at he
    simp only [sq3,dot3,Pi.sub_apply] at he ⊢
    linear_combination -he
  have hlen3 : q^2=C53GraphGeometry.sq y+C53GraphGeometry.sq A+2*dot y A := by
    have he := normraw v 3
    rw [href] at he
    change C53GraphGeometry.sq (-y-A)=q^2 at he
    simp only [sq3,dot3,Pi.sub_apply,Pi.neg_apply] at he ⊢
    linear_combination -he
  have hyW : dot y W=e/4-m*L/2 := by
    dsimp [W,e,m,L]
    simp only [dot3,Pi.add_apply] 
    simp only [dot3] at hlen1 hlen3
    linear_combination (hlen1-hlen3+hB-hA)/2
  have hwker := hkernel W
  rw [hAW,hBW,hyW,hCW] at hwker
  have htK : K*t=-(U*p-V*q)/2 := by rw [hK]; linear_combination -haxial/2
  have hcompat : 4*m*(R2-Q*L)=e*(3*L-2*Q) := by
    dsimp [m,L,R2,e] at hwker ⊢
    linear_combination 8*hwker-4*htK+(p-q)*huv
  have he' : e=s^2-r^2 := by dsimp [e,U,V]; ring
  rw [he'] at hdiff hcompat hyW
  refine ⟨?_⟩
  exact
    { A := A
      B := B
      c := c
      y := y
      j := j
      ξ := ξ
      Q := Q
      X := X
      Y := Y
      frame := href
      axis := hc2
      orth := hy
      radius := hR
      quarter := hj
      j_orth := hjc
      j_y := hyj
      j_sq := hj2
      cA := hcA
      cB := hcB
      sqA := hA
      sqB := hB
      sqW := hW
      curv := hcurv
      center_strict := hstrict
      t_lower := htl
      centered := hcentered
      normalized03 := hx03
      normalized14 := hx14
      r_lt_h := hrh
      s_lt_h := hsh
      p_lt_r := o.length10
      q_lt_s := o.length34
      cW := hCW
      yW := hyW
      Q_eq := rfl
      X_eq := rfl
      Y_eq := rfl
      Qp := hQp
      Qq := hQq
      QL := hQL
      XY := hXY
      kernel_dot := hkernel
      axial := haxial
      diff_eq := hdiff
      compat_eq := hcompat }

#print axioms normalize_stress
#print axioms normalized_differences
#print axioms kernel_in_frame
#print axioms actual_strict_path
end C53Lemma13Strict
