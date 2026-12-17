import C53Lemma17Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Lemma 17 (bull.tex): strict-center normalization and compatibility.
The same actual stress and feasible-circle data are used throughout. -/
open scoped BigOperators
noncomputable section
namespace C53Lemma17Strict
open C53Reduction C53Existence C53KKT C53GraphLift
open C53GraphGeometry C53ActualGraphFrames C53Lemma17Stress
open C53Lemma17Circle (bullTuple actual_circle strict_layers)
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
private theorem normraw (v : Z) (i : Fin 5) : C53GraphGeometry.sq (raw v i)=‖v.val i‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [C53GraphGeometry.sq,dot,raw,pow_two]
private theorem pairraw (v : Z) (i j : Fin 5) : C53GraphGeometry.sq (raw v i+raw v j)=‖v.val i+v.val j‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [C53GraphGeometry.sq,dot,raw,pow_two]

/-- The normalized reciprocal equations of the paper, with Q denoting J. -/
theorem normalized_differences (p q r s h θ k u v Q a b : ℝ)
    (hp : 0<p) (hq : 0<q)
    (hQ : Q=θ*p*q) (h0 : 1/p=θ*v) (h1 : 1/q=θ*(1-u))
    (ha : a=Q*(k-u)) (hb : b=Q*(v-k))
    (d3 : 1/r-1/h=θ*((k-u)*(1-u+v-k)))
    (d4 : 1/s-1/h=θ*((v-k)*(v+k-u))) :
    Q*v=q ∧ Q*(1-u)=p ∧ a+b=p+q-Q ∧
    p*q*Q*(1/r-1/h)=a*(p+b) ∧ p*q*Q*(1/s-1/h)=b*(q+a) := by
  have f0 : p*(θ*v)=1 := by rw [← h0]; field_simp [hp.ne']
  have f1 : q*(θ*(1-u))=1 := by rw [← h1]; field_simp [hq.ne']
  have hv : Q*v=q := by rw [hQ]; linear_combination q*f0
  have hu : Q*(1-u)=p := by rw [hQ]; linear_combination p*f1
  have hab : a+b=p+q-Q := by linear_combination ha+hb+hv+hu
  refine ⟨hv,hu,hab,?_,?_⟩
  · calc
      _ = Q^2*((k-u)*(1-u+v-k)) := by rw [d3,hQ]; ring
      _ = (Q*(k-u))*(Q*(1-u)+Q*(v-k)) := by ring
      _ = _ := by rw [← ha,← hb,hu]
  · calc
      _ = Q^2*((v-k)*(v+k-u)) := by rw [d4,hQ]; ring
      _ = (Q*(v-k))*(Q*v+Q*(k-u)) := by ring
      _ = _ := by rw [← ha,← hb,hv]

/-- Dot the actual kernel, scaled by Q, against any vector. -/
theorem kernel_in_frame (v : Z) (o : BullData v) (A B c z : V3)
    (href : raw v=bullTuple A B c z) (p q Q a b : ℝ)
    (hp : Q*(1-o.y 3)=p) (hq : Q*o.y 4=q)
    (ha : a=Q*(o.y 2-o.y 3)) (hb : b=Q*(o.y 4-o.y 2)) :
    ∀ d : V3, Q*dot z d+p*dot A d-q*dot B d-(a-b)/2*dot c d=0 := by
  have hraw (i : Fin 3) : Q*z i+p*A i-q*B i-(a-b)/2*c i=0 := by
    have he := congrArg (EuclideanSpace.projₗ i) o.kernel
    rw [map_sum] at he
    simp only [map_smul,smul_eq_mul,map_zero,sum5] at he
    change o.y 0*raw v 0 i+(o.y 1*raw v 1 i+(o.y 2*raw v 2 i+
      (o.y 3*raw v 3 i+o.y 4*raw v 4 i)))=0 at he
    rw [href,o.zero0,o.one1] at he
    simp [bullTuple,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at he
    linear_combination -Q*he-A i*hp+B i*hq-c i*ha/2+c i*hb/2
  intro d
  simp only [dot3]
  linear_combination d 0*hraw 0+d 1*hraw 1+d 2*hraw 2

/-- Pure algebra of the two compatibility identities in bull.tex. -/
theorem compatibility (p q r s h t ε Q a b e : ℝ)
    (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (he : e=s^2-r^2) (hab : a+b=p+q-Q)
    (hax : 2*t*(a-b)=(t-ε)*(p-q)+e*(p+q))
    (g3 : p*q*Q*(1/r-1/h)=a*(p+b))
    (g4 : p*q*Q*(1/s-1/h)=b*(q+a))
    (hw : Q*(e/4-(p-q)*(p+q)/2)+p*((1-ε)/2-e/4)-
      q*((1-ε)/2+e/4)-(a-b)*(t-ε)/4=0) :
    let L := p+q
    let m := p-q
    let C := (3-ε/t)*L-2*Q
    let K := 1-ε-(t-ε)^2/(4*t)-Q*L
    4*m*K=e*C ∧ 4*p*q*Q*e/(r*s*(r+s))=C*m+e*L^2/t := by
  dsimp only
  have hrec : 1/r-1/s=e/(r*s*(r+s)) := by
    rw [he]
    field_simp [hr.ne',hs.ne',(add_pos hr hs).ne'] <;> ring
  have hd : p*q*Q*(1/r-1/s)=a*p-b*q := by linear_combination g3-g4
  have hd' : 4*p*q*Q*e/(r*s*(r+s))=4*(a*p-b*q) := by
    calc
      _ = 4*(p*q*Q*(1/r-1/s)) := by rw [hrec]; ring
      _ = _ := by rw [hd]
  constructor
  · apply sub_eq_zero.mp
    have hmul : (4*(p-q)*(1-ε-(t-ε)^2/(4*t)-Q*(p+q))-
        e*((3-ε/t)*(p+q)-2*Q))*t=0 := by
      calc
        _ = 4*(p-q)*(t*(1-ε)-(t-ε)^2/4-t*Q*(p+q))-
          e*((3*t-ε)*(p+q)-2*Q*t) := by field_simp [ht.ne'] <;> ring
        _ = 0 := by linear_combination 8*t*hw+(t-ε)*hax
    exact (mul_eq_zero.mp hmul).resolve_right ht.ne'
  · rw [hd']
    apply sub_eq_zero.mp
    have hmul : (4*(a*p-b*q)-(((3-ε/t)*(p+q)-2*Q)*(p-q)+e*(p+q)^2/t))*t=0 := by
      calc
        _ = 4*(a*p-b*q)*t-((3*t-ε)*(p+q)-2*Q*t)*(p-q)-e*(p+q)^2 := by
          field_simp [ht.ne'] <;> ring
        _ = 0 := by linear_combination (p+q)*hax+2*t*(p-q)*hab
    exact (mul_eq_zero.mp hmul).resolve_right ht.ne'

/-- Actual strict-center data. Q is the manuscript's J; z is the moving
radius, j its quarter turn. All lengths are those of the original tuple. -/
structure StrictBull (v : Z) where
  o : BullData v
  A : V3
  B : V3
  c : V3
  z : V3
  j : V3
  Q : ℝ
  a : ℝ
  b : ℝ
  frame : raw v=bullTuple A B c z
  axis : C53GraphGeometry.sq c=‖v.val 2‖^2
  orth : dot z c=0
  radius : C53GraphGeometry.sq z=1-‖v.val 2‖^2/4
  quarter : j=C53Lemma13Circle.J c z ‖v.val 2‖
  j_sq : C53GraphGeometry.sq j=C53GraphGeometry.sq z
  z_j : dot z j=0
  j_c : dot j c=0
  cA : dot c A=(1-‖v.val 3‖^2)/2
  cB : dot c B=(1-‖v.val 4‖^2)/2
  sqA : C53GraphGeometry.sq A=1-‖v.val 2‖^2/4-(1-‖v.val 3‖^2)/2
  sqB : C53GraphGeometry.sq B=1-‖v.val 2‖^2/4-(1-‖v.val 4‖^2)/2
  curv : (dot z B/‖v.val 0‖-(dot j B)^2/‖v.val 0‖^3)+
    (-dot z A/‖v.val 1‖-(dot j A)^2/‖v.val 1‖^3)≤0
  strict : ∀ i : Fin 5, ‖v.val i‖<1
  sigma_zero : ∀ i : Fin 5, o.σ i=0
  rh : ‖v.val 3‖<‖v.val 2‖
  sh : ‖v.val 4‖<‖v.val 2‖
  eps_pos : 0<C53Slack.delta v.val 0 1
  core : ‖v.val 2‖^2+‖v.val 3‖^2+‖v.val 4‖^2=2+C53Slack.delta v.val 0 1
  t_lower : (2+C53Slack.delta v.val 0 1)/3<‖v.val 2‖^2
  Q_eq : Q=o.θ*‖v.val 0‖*‖v.val 1‖
  Qv : Q*o.y 4=‖v.val 1‖
  Qu : Q*(1-o.y 3)=‖v.val 0‖
  a_eq : a=Q*(o.y 2-o.y 3)
  b_eq : b=Q*(o.y 4-o.y 2)
  a_pos : 0<a
  b_pos : 0<b
  Qp : ‖v.val 0‖<Q
  Qq : ‖v.val 1‖<Q
  QL : Q<‖v.val 0‖+‖v.val 1‖
  ab : a+b=‖v.val 0‖+‖v.val 1‖-Q
  sqW : C53GraphGeometry.sq (A+B)=1-C53Slack.delta v.val 0 1
  cW : dot c (A+B)=(‖v.val 2‖^2-C53Slack.delta v.val 0 1)/2
  zW : dot z (A+B)=(‖v.val 4‖^2-‖v.val 3‖^2)/4-
    (‖v.val 0‖-‖v.val 1‖)*(‖v.val 0‖+‖v.val 1‖)/2
  kernel_dot : ∀ d : V3, Q*dot z d+‖v.val 0‖*dot A d-‖v.val 1‖*dot B d-(a-b)/2*dot c d=0
  axial : ‖v.val 2‖^2*(a-b)=(1-‖v.val 3‖^2)*‖v.val 0‖-(1-‖v.val 4‖^2)*‖v.val 1‖
  diff3 : ‖v.val 0‖*‖v.val 1‖*Q*(1/‖v.val 3‖-1/‖v.val 2‖)=a*(‖v.val 0‖+b)
  diff4 : ‖v.val 0‖*‖v.val 1‖*Q*(1/‖v.val 4‖-1/‖v.val 2‖)=b*(‖v.val 1‖+a)
  compat_eq : let p := ‖v.val 0‖; let q := ‖v.val 1‖; let t := ‖v.val 2‖^2
              let ε := C53Slack.delta v.val 0 1
              let e := ‖v.val 4‖^2-‖v.val 3‖^2
              let L := p+q; let C := (3-ε/t)*L-2*Q
              let K := 1-ε-(t-ε)^2/(4*t)-Q*L
              4*(p-q)*K=e*C
  diff_eq : let p := ‖v.val 0‖; let q := ‖v.val 1‖; let t := ‖v.val 2‖^2
            let ε := C53Slack.delta v.val 0 1
            let r := ‖v.val 3‖; let s := ‖v.val 4‖
            let e := s^2-r^2; let L := p+q; let C := (3-ε/t)*L-2*Q
            4*p*q*Q*e/(r*s*(r+s))=C*(p-q)+e*L^2/t

/-- The actual strict Bull geometry yields the two original compatibility
identities. No final numerical comparison is assumed or asserted. -/
theorem actual_strict_bull (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=bull) : Nonempty (StrictBull v) := by
  obtain ⟨o⟩ := actual_data v hm hg
  obtain ⟨A,B,c,z,j,href,hy,hR,hj,hj2,hyj,hjc,hcA,hcB,hA,hB,hcurv⟩ := actual_circle v hm hg o
  obtain ⟨hall,hσ,hrh,hsh⟩ := strict_layers v hm hg o
  let p := ‖v.val 0‖
  let q := ‖v.val 1‖
  let h := ‖v.val 2‖
  let r := ‖v.val 3‖
  let s := ‖v.val 4‖
  let t := h^2
  let U := 1-r^2
  let V := 1-s^2
  let ε := C53Slack.delta v.val 0 1
  let e := U-V
  let L := p+q
  let m := p-q
  let Q := o.θ*p*q
  let a := Q*(o.y 2-o.y 3)
  let b := Q*(o.y 4-o.y 2)
  have hpall := C53FeasibleFamily.positive_at_maximum v.val hm
  have hp : 0<p := hpall 0
  have hq : 0<q := hpall 1
  have hh : 0<h := hpall 2
  have hr : 0<r := hpall 3
  have hs : 0<s := hpall 4
  have ht : 0<t := pow_pos hh 2
  have hQ : 0<Q := mul_pos (mul_pos o.theta_pos hp) hq
  have ha : 0<a := mul_pos hQ (sub_pos.mpr o.order32)
  have hb : 0<b := mul_pos hQ (sub_pos.mpr o.order24)
  have heps : 0<ε := C53ExactGraphInputs.slack_positive v hm.1 0 1 (by rw [hg]; decide)
  have hrec (i : Fin 5) : 1/‖v.val i‖=o.θ*C53TriangleStress.f o.y o.H i := by
    simpa only [hσ i,zero_add] using o.reciprocal i
  have f0 : 1/p=o.θ*o.y 4 := by
    change 1/‖v.val 0‖=_
    rw [hrec 0,o.terms0]
  have f1 : 1/q=o.θ*(1-o.y 3) := by
    change 1/‖v.val 1‖=_
    rw [hrec 1,o.terms1]
  have d3 : 1/r-1/h=o.θ*((o.y 2-o.y 3)*(1-o.y 3+o.y 4-o.y 2)) := by
    change 1/‖v.val 3‖-1/‖v.val 2‖=_
    rw [hrec 3,hrec 2,o.terms3,o.terms2]
    ring
  have d4 : 1/s-1/h=o.θ*((o.y 4-o.y 2)*(o.y 4+o.y 2-o.y 3)) := by
    change 1/‖v.val 4‖-1/‖v.val 2‖=_
    rw [hrec 4,hrec 2,o.terms4,o.terms2]
    ring
  obtain ⟨hQv,hQu,hab,g3,g4⟩ := normalized_differences p q r s h o.θ (o.y 2) (o.y 3) (o.y 4) Q a b
    hp hq rfl f0 f1 rfl rfl d3 d4
  have hQp : p<Q := by
    have he := mul_pos hQ o.pos3
    nlinarith only [hQu,he]
  have hQq : q<Q := by
    have he := mul_pos hQ (sub_pos.mpr o.lt4)
    nlinarith only [hQv,he]
  have hQL : Q<L := by dsimp only [L]; linarith only [hab,ha,hb]
  have hk := kernel_in_frame v o A B c z href p q Q a b hQu hQv rfl rfl
  have hc : c=raw v 2 := by simpa [bullTuple] using (congrFun href (2:Fin 5)).symm
  have hc2 : C53GraphGeometry.sq c=t := by rw [hc,normraw]
  rw [hc2] at hR
  change dot c A=U/2 at hcA
  change dot c B=V/2 at hcB
  change C53GraphGeometry.sq A=1-t/4-U/2 at hA
  change C53GraphGeometry.sq B=1-t/4-V/2 at hB
  let W := A+B
  have hW : C53GraphGeometry.sq W=1-ε := by
    have he := pairraw v 0 1
    rw [href] at he
    change C53GraphGeometry.sq ((z-B)+(-z-A))=‖v.val 0+v.val 1‖^2 at he
    have he' : ‖v.val 0+v.val 1‖^2=1-ε := by dsimp [ε,C53Slack.delta]; ring
    rw [he'] at he
    dsimp only [W]
    simp only [sq3,Pi.add_apply,Pi.sub_apply,Pi.neg_apply] at he ⊢
    linear_combination he
  have active (i j : Fin 5) (hne : i≠j) (ha : actualGraph v i j=false) :
      C53GraphGeometry.sq (raw v i+raw v j)=1 := by
    have hz := C53ExactGraphInputs.slack_zero v i j hne ha
    unfold C53Slack.delta at hz
    rw [pairraw]
    linarith only [hz]
  have h23 := active 2 3 (by decide) (by rw [hg]; decide)
  have h24 := active 2 4 (by decide) (by rw [hg]; decide)
  have h34 := active 3 4 (by decide) (by rw [hg]; decide)
  rw [href] at h23 h24 h34
  change C53GraphGeometry.sq (c+(A-(1/2:ℝ) • c))=1 at h23
  change C53GraphGeometry.sq (c+(B-(1/2:ℝ) • c))=1 at h24
  change C53GraphGeometry.sq ((A-(1/2:ℝ) • c)+(B-(1/2:ℝ) • c))=1 at h34
  have hrraw := normraw v 3
  have hsraw := normraw v 4
  rw [href] at hrraw hsraw
  change C53GraphGeometry.sq (A-(1/2:ℝ) • c)=r^2 at hrraw
  change C53GraphGeometry.sq (B-(1/2:ℝ) • c)=s^2 at hsraw
  have hcore : t+r^2+s^2=2+ε := by
    have hw := hW
    dsimp only [W] at hw
    have hc' := hc2
    simp only [sq3,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h23 h24 h34 hw hrraw hsraw hc'
    linear_combination h23+h24+h34-hw-hrraw-hsraw-hc'
  have huv : U+V=t-ε := by dsimp only [U,V]; linarith only [hcore]
  have htl : (2+ε)/3<t := by
    have hr2 : r^2<h^2 := by nlinarith only [mul_pos (sub_pos.mpr hrh) (add_pos hh hr)]
    have hs2 : s^2<h^2 := by nlinarith only [mul_pos (sub_pos.mpr hsh) (add_pos hh hs)]
    change r^2<t at hr2
    change s^2<t at hs2
    linarith only [hcore,hr2,hs2]
  have hcAs : dot A c=U/2 := by
    have he : dot A c=dot c A := by simp only [dot3]; ring
    rw [he,hcA]
  have hcBs : dot B c=V/2 := by
    have he : dot B c=dot c B := by simp only [dot3]; ring
    rw [he,hcB]
  have hax := hk c
  rw [hy,hcAs,hcBs,show dot c c=t from hc2] at hax
  have haxial : t*(a-b)=U*p-V*q := by linear_combination -2*hax
  have hax' : 2*t*(a-b)=(t-ε)*(p-q)+e*(p+q) := by
    dsimp only [e]
    linear_combination 2*haxial+(p-q)*huv
  have hWsum : dot A W+dot B W=1-ε := by
    have he := hW
    dsimp only [W] at he ⊢
    simp only [dot3,sq3,Pi.add_apply] at he ⊢
    linear_combination he
  have hWdiff : dot A W-dot B W= -e/2 := by
    dsimp only [W,e]
    simp only [dot3,Pi.add_apply,sq3] at hA hB ⊢
    linear_combination hA-hB
  have hAW : dot A W=(1-ε)/2-e/4 := by linarith only [hWsum,hWdiff]
  have hBW : dot B W=(1-ε)/2+e/4 := by linarith only [hWsum,hWdiff]
  have hCW : dot c W=(t-ε)/2 := by
    dsimp only [W]
    simp only [dot3,Pi.add_apply] at hcA hcB ⊢
    linear_combination hcA+hcB+huv/2
  have hlen0 : p^2=C53GraphGeometry.sq z+C53GraphGeometry.sq B-2*dot z B := by
    have he := normraw v 0
    rw [href] at he
    change C53GraphGeometry.sq (z-B)=p^2 at he
    simp only [sq3,dot3,Pi.sub_apply] at he ⊢
    linear_combination -he
  have hlen1 : q^2=C53GraphGeometry.sq z+C53GraphGeometry.sq A+2*dot z A := by
    have he := normraw v 1
    rw [href] at he
    change C53GraphGeometry.sq (-z-A)=q^2 at he
    simp only [sq3,dot3,Pi.sub_apply,Pi.neg_apply] at he ⊢
    linear_combination -he
  have hzW : dot z W=e/4-m*L/2 := by
    dsimp only [W,e,m,L]
    simp only [dot3,Pi.add_apply]
    simp only [dot3] at hlen0 hlen1
    linear_combination (hlen0-hlen1+hB-hA)/2
  have hwker := hk W
  rw [hzW,hAW,hBW,hCW] at hwker
  have he' : e=s^2-r^2 := by dsimp only [e,U,V]; ring
  have hwker' : Q*(e/4-(p-q)*(p+q)/2)+p*((1-ε)/2-e/4)-
      q*((1-ε)/2+e/4)-(a-b)*(t-ε)/4=0 := by
    dsimp only [m,L] at hwker
    linear_combination hwker
  obtain ⟨hcompat,hdiff⟩ := compatibility p q r s h t ε Q a b e hr hs ht he' hab hax' g3 g4 hwker'
  change 4*(p-q)*(1-ε-(t-ε)^2/(4*t)-Q*(p+q))=e*((3-ε/t)*(p+q)-2*Q) at hcompat
  change 4*p*q*Q*e/(r*s*(r+s))=((3-ε/t)*(p+q)-2*Q)*(p-q)+e*(p+q)^2/t at hdiff
  rw [he'] at hcompat hdiff hzW
  exact ⟨{
    o := o
    A := A
    B := B
    c := c
    z := z
    j := j
    Q := Q
    a := a
    b := b
    frame := href
    axis := hc2
    orth := hy
    radius := hR
    quarter := hj
    j_sq := hj2
    z_j := hyj
    j_c := hjc
    cA := hcA
    cB := hcB
    sqA := hA
    sqB := hB
    curv := hcurv
    strict := hall
    sigma_zero := hσ
    rh := hrh
    sh := hsh
    eps_pos := heps
    core := hcore
    t_lower := htl
    Q_eq := rfl
    Qv := hQv
    Qu := hQu
    a_eq := rfl
    b_eq := rfl
    a_pos := ha
    b_pos := hb
    Qp := hQp
    Qq := hQq
    QL := hQL
    ab := hab
    sqW := hW
    cW := hCW
    zW := hzW
    kernel_dot := hk
    axial := haxial
    diff3 := g3
    diff4 := g4
    compat_eq := hcompat
    diff_eq := hdiff }⟩

/-- Orthogonal projection of A+B onto c-perp, as in the paper's W₂. -/
theorem projected_W (v : Z) (d : StrictBull v) (hh : 0<‖v.val 2‖) :
    let t := ‖v.val 2‖^2
    let ε := C53Slack.delta v.val 0 1
    let W := d.A+d.B
    C53GraphGeometry.sq (W-((dot d.c W)/t) • d.c)=1-ε-(t-ε)^2/(4*t) := by
  dsimp only
  let t := ‖v.val 2‖^2
  let ε := C53Slack.delta v.val 0 1
  let W := d.A+d.B
  have ht : 0<t := pow_pos hh 2
  have hc : C53GraphGeometry.sq d.c=t := d.axis
  have hw : C53GraphGeometry.sq W=1-ε := d.sqW
  have hcw : dot d.c W=(t-ε)/2 := d.cW
  change C53GraphGeometry.sq (W-((dot d.c W)/t) • d.c)=1-ε-(t-ε)^2/(4*t)
  have he : C53GraphGeometry.sq (W-((dot d.c W)/t) • d.c)=
      C53GraphGeometry.sq W-2*(dot d.c W/t)*dot d.c W+(dot d.c W/t)^2*C53GraphGeometry.sq d.c := by
    simp only [sq3,dot3,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,hw,hcw,hc]
  field_simp [ht.ne'] <;> ring

#print axioms normalized_differences
#print axioms kernel_in_frame
#print axioms compatibility
#print axioms actual_strict_bull
#print axioms projected_W
end C53Lemma17Strict
