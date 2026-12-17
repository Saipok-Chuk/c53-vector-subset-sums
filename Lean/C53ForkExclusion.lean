import C53ActualGraphFrames
import C53SingletonStress
import C53ForkScalarBridge
import Mathlib.Tactic.LinearCombination

/-! Candidate for the entire canonical fork exclusion (paper Lemma 14).
No graph-specific scalar or stationarity hypotheses occur in the public theorem. -/
open scoped BigOperators Matrix
noncomputable section
namespace C53ForkExclusion
open C53Reduction C53Existence C53KKT C53GraphLift C53ExactGraphInputs
open C53ActualGraphFrames C53GraphGeometry C53SingletonStress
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
private theorem sq_nonneg' (x : V3) : 0≤C53GraphGeometry.sq x := by
  rw [sq3]; nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
private theorem sq_zero' (x : V3) (h : C53GraphGeometry.sq x=0) : x=0 := by
  rw [sq3] at h
  have h0 : x 0=0 := sq_eq_zero_iff.mp (by nlinarith only [h,sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)] : (x 0)^2=0)
  have h1 : x 1=0 := sq_eq_zero_iff.mp (by nlinarith only [h,sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)] : (x 1)^2=0)
  have h2 : x 2=0 := sq_eq_zero_iff.mp (by nlinarith only [h,sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)] : (x 2)^2=0)
  funext k; fin_cases k
  · exact h0
  · exact h1
  · exact h2
private theorem normraw (v : Z) (i : Fin 5) : C53GraphGeometry.sq (raw v i)=‖v.val i‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [C53GraphGeometry.sq,dot,raw,pow_two]
private theorem pairraw (v : Z) (i j : Fin 5) : C53GraphGeometry.sq (raw v i+raw v j)=‖v.val i+v.val j‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [C53GraphGeometry.sq,dot,raw,pow_two]

/-- Lemma 14, in the exact labeled form needed by global_coverage_of_five. -/
theorem exclude_fork (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=fork) : False := by
  classical
  obtain ⟨m,D,y,z,href,hm2,hDy,hDz,hyD,hzy,hmy⟩ := fork_frame v hg
  obtain ⟨_,hstrict,hslack⟩ := fork_slack v hm hg
  have hT := C53KernelClosure.strict_slack_at_maximum v hm
  obtain ⟨l,η,σ,τ,hτ,hno,hl,hkl,hσ,hσzero,hpair,hzero,hrec⟩ := actual_singleton_stress v hm
  let L := l 0+l 2-l 3-l 4
  let φ := fun i : Fin 5 => 1/‖v.val i‖-σ i
  have hφ (i : Fin 5) : φ i=η i+(∑ j,η j)+2*τ*(l i)^2 := by dsimp [φ]; linarith only [hrec i]
  have h01 := hzero 0 1 (by rw [hg]; decide)
  have h12 := hzero 1 2 (by rw [hg]; decide)
  have h13 := hzero 1 3 (by rw [hg]; decide)
  have h34 := hzero 3 4 (by rw [hg]; decide)
  obtain ⟨hf1,hf4,hf3⟩ := fork_reciprocals l η τ φ hl h01 h12 h13 h34 hφ
  have hp := C53FeasibleFamily.positive_at_maximum v.val hm
  have hδ := slack_positive v hm.1 1 3 (by rw [hg]; decide)
  let a := ‖v.val 1‖
  let b := ‖v.val 4‖
  let d := ‖v.val 3‖
  have ha : 0<a := hp 1
  have hb : 0<b := hp 4
  have hd : 0<d := hp 3
  change a^2+b^2=(4-C53Slack.T v.val)/3 at hstrict
  change b^2-d^2=C53Slack.delta v.val 1 3 at hslack
  have hab : a^2+b^2<1 := by linarith only [hstrict,hT]
  have ha1 : a<1 := by
    by_contra! hh
    nlinarith only [hab,sq_nonneg b,mul_nonneg (sub_nonneg.mpr hh) (show 0≤a+1 by positivity)]
  have hb1 : b<1 := by
    by_contra! hh
    nlinarith only [hab,sq_nonneg a,mul_nonneg (sub_nonneg.mpr hh) (show 0≤b+1 by positivity)]
  have hd1 : d<1 := by
    by_contra! hh
    nlinarith only [hab,hslack,hδ,sq_nonneg a,mul_nonneg (sub_nonneg.mpr hh) (show 0≤d+1 by positivity)]
  have hσ1 := hσzero 1 ha1
  have hσ4 := hσzero 4 hb1
  have hσ3 := hσzero 3 hd1
  dsimp [φ] at hf1 hf4 hf3
  rw [hσ1,sub_zero] at hf1
  rw [hσ4,sub_zero] at hf4
  rw [hσ3,sub_zero] at hf3
  change 1/a=τ*(l 1-l 3)*(l 1-l 4) at hf1
  change 1/b=τ*(l 1-l 4)*L at hf4
  change (η 1+η 4-τ*l 1*l 4)+1/d=τ*(l 1-l 3)*L at hf3
  have h14 := hpair 1 4 (by decide)
  have hL : L≠0 := by
    intro h; rw [h,mul_zero] at hf4; exact (ne_of_gt (one_div_pos.mpr hb)) hf4
  have h13' : l 1-l 3≠0 := by
    intro h; rw [h,mul_zero,zero_mul] at hf1; exact (ne_of_gt (one_div_pos.mpr ha)) hf1
  have h14' : l 1-l 4≠0 := by
    intro h; simp only [h,mul_zero,zero_mul] at hf4; exact (ne_of_gt (one_div_pos.mpr hb)) hf4
  let β := (l 1-l 3)/L
  let γ := (l 1-l 4)/L
  have hβL : β*L=l 1-l 3 := div_mul_cancel₀ _ hL
  have hγL : γ*L=l 1-l 4 := div_mul_cancel₀ _ hL
  have hratio : β=b/a := by
    apply (eq_div_iff ha.ne').2
    have h1 := (div_eq_iff ha.ne').1 hf1
    have h4 := (div_eq_iff hb.ne').1 hf4
    have h1' : a*τ*(l 1-l 3)*(l 1-l 4)=1 := by nlinarith only [h1]
    have h4' : b*τ*(l 1-l 4)*L=1 := by nlinarith only [h4]
    have hprod : (a*β-b)*(τ*(l 1-l 4)*L)=0 := by
      have h := congrArg (fun x : ℝ => a*τ*(l 1-l 4)*x) hβL
      nlinarith only [h,h1',h4']
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (mul_ne_zero (mul_ne_zero hτ.ne' h14') hL))
    simpa only [mul_comm] using he
  have hβ : 0<β := by rw [hratio]; positivity
  have hγ : 0<γ := by
    have hh : 0<τ*γ*L^2 := by
      have he : τ*γ*L^2=1/b := by
        have h := congrArg (fun x : ℝ => τ*L*x) hγL
        nlinarith only [h,hf4]
      rw [he]; positivity
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hτ.le hn) (sq_nonneg L))) hh
  have hγd : γ*a≤d := by
    have hprod : τ*γ*L^2=1/b := by
      have h := congrArg (fun x : ℝ => τ*L*x) hγL
      nlinarith only [h,hf4]
    have hprod' : τ*β*L^2=(η 1+η 4-τ*l 1*l 4)+1/d := by
      have h := congrArg (fun x : ℝ => τ*L*x) hβL
      nlinarith only [h,hf3]
    have hβa : β*a=b := (eq_div_iff ha.ne').1 hratio
    have h1 : τ*β*L^2*γ*a=1 := by
      calc
        _ = (τ*γ*L^2)*(β*a) := by ring
        _ = 1 := by rw [hprod,hβa]; field_simp [hb.ne']
    have h2 := mul_nonneg h14 (show 0≤γ*a by positivity)
    have h3 := congrArg (fun x : ℝ => γ*a*x) hprod'
    have hh : γ*a*(1/d)≤1 := by nlinarith only [h1,h2,h3]
    have hmul := mul_le_mul_of_nonneg_right hh hd.le
    have hcancel : γ*a*(1/d)*d=γ*a := by field_simp [hd.ne']
    linarith only [hmul,hcancel]
  -- Obtain the projected kernel equation without choosing an orthonormal basis.
  let P := β • y+γ • z
  let k := -(l 0-l 2)/L
  have hkernel := C53StressInputs.coord_kernel v.val l hkl
  have hproj : m=P+k • D := by
    funext i
    have hh := congrArg (EuclideanSpace.projₗ i) hkernel
    rw [map_sum] at hh
    simp only [map_smul,smul_eq_mul,map_zero,sum5] at hh
    change l 0*raw v 0 i+(l 1*raw v 1 i+(l 2*raw v 2 i+(l 3*raw v 3 i+l 4*raw v 4 i)))=0 at hh
    rw [href] at hh
    simp [Pi.add_apply,Pi.sub_apply,Pi.neg_apply] at hh
    simp only [P,k,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply eq_of_sub_eq_zero
    have hmul : L*(m i-(β*y i+γ*z i+(-(l 0-l 2)/L)*D i))=0 := by
      have h1 := congrArg (fun t : ℝ => t*y i) hβL
      have h2 := congrArg (fun t : ℝ => t*z i) hγL
      have h3 : L*(-(l 0-l 2)/L)=-(l 0-l 2) := by field_simp [hL] <;> ring
      have h4 := congrArg (fun t : ℝ => t*D i) h3
      dsimp [L] at hh h1 h2 h4 ⊢
      nlinarith only [hh,h1,h2,h4]
    exact (mul_eq_zero.mp hmul).resolve_left hL
  let u := C53GraphGeometry.sq y
  let r := a^2
  let c := C53Slack.delta v.val 1 3
  let k2 := C53GraphGeometry.sq (k • D)
  have hr : 0<r := by dsimp [r]; positivity
  have hrY : C53GraphGeometry.sq (y+z)=r := by
    have hh := normraw v 1
    rw [href] at hh
    change C53GraphGeometry.sq (-y-z)=a^2 at hh
    have he : -y-z=-(y+z) := by abel
    rw [he] at hh
    simpa only [C53GraphGeometry.sq,dot,Pi.neg_apply,neg_mul_neg] using hh
  have hru : r<4*u := by
    have he : C53GraphGeometry.sq (y-z)=4*u-r := by
      simp only [sq3,Pi.add_apply,Pi.sub_apply] at hrY hzy ⊢
      dsimp [u]; rw [sq3]; nlinarith only [hrY,hzy]
    have hnon := sq_nonneg' (y-z)
    by_contra! hh
    have hz0 : C53GraphGeometry.sq (y-z)=0 := by linarith only [he,hnon,hh]
    have hsame : y=z := sub_eq_zero.mp (sq_zero' _ hz0)
    have hv : v.val 3=v.val 4 := by
      ext i
      have h3 := congrFun (congrFun href 3) i
      have h4 := congrFun (congrFun href 4) i
      change v.val 3 i=(y-m) i at h3
      change v.val 4 i=(z-m) i at h4
      rw [hsame] at h3
      exact h3.trans h4.symm
    have hdep : (1:ℝ) • v.val 3+(-1:ℝ) • v.val 4=0 := by rw [hv]; simp
    have habs := C53Nondegenerate.independent_pair v.val hm 3 4 (by decide) 1 (-1) hdep
    norm_num at habs
  have hY3 : C53GraphGeometry.sq (y-m)=d^2 := by
    have hh := normraw v 3
    rw [href] at hh
    exact hh
  have hZ4 : C53GraphGeometry.sq (z-m)=b^2 := by
    have hh := normraw v 4
    rw [href] at hh
    exact hh
  have hMz : C53GraphGeometry.sq (m+z)=1-c := by
    have hh := pairraw v 1 3
    rw [href] at hh
    change C53GraphGeometry.sq ((-y-z)+(y-m))=‖v.val 1+v.val 3‖^2 at hh
    have he : (-y-z)+(y-m)=-(m+z) := by abel
    rw [he] at hh
    change _=1-(1-‖v.val 1+v.val 3‖^2)
    simpa only [C53GraphGeometry.sq,dot,Pi.neg_apply,neg_mul_neg,sub_sub_cancel] using hh
  have hmy' : dot m y=β*u+γ*dot y z := by
    have he := congrArg (fun X : V3 => dot X y) hproj
    simp only [dot3, P, Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he hDy ⊢
    dsimp [u]; rw [sq3]
    have hh := congrArg (fun t : ℝ => k*t) hDy
    nlinarith only [he,hh]
  have hmz' : dot m z=β*dot y z+γ*u := by
    have he := congrArg (fun X : V3 => dot X z) hproj
    simp only [dot3, P, Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he hDz hzy ⊢
    dsimp [u]; rw [sq3]
    have hh := congrArg (fun t : ℝ => k*t) hDz
    have hh' := congrArg (fun t : ℝ => γ*t) hzy
    simp only [sq3] at hh'
    nlinarith only [he,hh,hh']
  have hdot : 2*dot y z=r-2*u := by
    simp only [dot3,sq3,Pi.add_apply] at hrY hzy ⊢
    dsimp [u]; rw [sq3]; nlinarith only [hrY,hzy]
  have hcdef : c=(β-γ)*(4*u-r) := by
    have hh : c=2*(dot m y-dot m z) := by
      simp only [dot3,sq3,Pi.add_apply] at hmy hMz hzy ⊢
      nlinarith only [hmy,hMz,hzy]
    have hm := congrArg (fun t : ℝ => (β-γ)*t) hdot
    nlinarith only [hh,hmy',hmz',hm]
  have hsdef : 1-b^2=(β+γ)*r := by
    have hh : 1-b^2=2*(dot m y+dot m z) := by
      simp only [dot3,sq3,Pi.add_apply,Pi.sub_apply] at hmy hZ4 hzy ⊢
      nlinarith only [hmy,hZ4,hzy]
    have hh' := congrArg (fun t : ℝ => (β+γ)*t) hdot
    nlinarith only [hh,hmy',hmz',hh']
  have hx3 : d^2=2*u-1/2 := by
    simp only [sq3,Pi.add_apply,Pi.sub_apply] at hmy hY3 hm2 ⊢
    dsimp [u]; rw [sq3]; nlinarith only [hmy,hY3,hm2]
  have hx4 : b^2=β^2*r := by
    have h := congrArg (fun t : ℝ => t^2) ((eq_div_iff ha.ne').1 hratio)
    dsimp [r]; nlinarith only [h]
  have h3 : γ^2*r≤d^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hγd) (show 0≤d+γ*a by positivity)
    dsimp [r]; nlinarith only [h]
  have hk2 : k2=1/4-u*(β-γ)^2-β*γ*r := by
    have he : C53GraphGeometry.sq m=C53GraphGeometry.sq P+k2 := by
      have hh := congrArg C53GraphGeometry.sq hproj
      simp only [sq3, P,k2,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
      have hy' := congrArg (fun t : ℝ => 2*k*β*t) hDy
      have hz' := congrArg (fun t : ℝ => 2*k*γ*t) hDz
      simp only [dot3] at hy' hz'
      nlinarith only [hh,hy',hz']
    have hP : C53GraphGeometry.sq P=u*(β-γ)^2+β*γ*r := by
      calc
        C53GraphGeometry.sq P =
            β^2*C53GraphGeometry.sq y + 2*β*γ*dot y z +
              γ^2*C53GraphGeometry.sq z := by
          simp only [P,sq3,dot3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
          ring
        _ = (β^2+γ^2)*u + β*γ*(2*dot y z) := by
          rw [hzy]
          change β^2*u + 2*β*γ*dot y z + γ^2*u = _
          ring
        _ = u*(β-γ)^2+β*γ*r := by
          rw [hdot]
          ring
    linarith only [he,hP,hm2]
  have hD : C53GraphGeometry.sq D=1-u := by dsimp [u]; linarith only [hyD]
  have hmD : dot m D=k*C53GraphGeometry.sq D := by
    have hh := congrArg (fun X : V3 => dot X D) hproj
    have hy' := congrArg (fun t : ℝ => β*t) hDy
    have hz' := congrArg (fun t : ℝ => γ*t) hDz
    simp only [dot3,sq3,P,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh hy' hz' ⊢
    nlinarith only [hh,hy',hz']
  have hleaf0 : C53GraphGeometry.sq (m+D)≤1 := by
    have hh := normraw v 0
    rw [href] at hh
    change C53GraphGeometry.sq (m+D)=‖v.val 0‖^2 at hh
    rw [hh]
    have h := hm.1.2.1 0
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤1+‖v.val 0‖ by positivity)]
  have hleaf2 : C53GraphGeometry.sq (m-D)≤1 := by
    have hh := normraw v 2
    rw [href] at hh
    change C53GraphGeometry.sq (m-D)=‖v.val 2‖^2 at hh
    rw [hh]
    have h := hm.1.2.1 2
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤1+‖v.val 2‖ by positivity)]
  have hbound : 4*(1-u)*k2≤(u-1/4)^2 := by
    have hplus : 2*dot m D≤u-1/4 := by
      simp only [sq3,dot3,Pi.add_apply] at hleaf0 hm2 hD ⊢
      nlinarith only [hleaf0,hm2,hD]
    have hminus : -2*dot m D≤u-1/4 := by
      simp only [sq3,dot3,Pi.sub_apply] at hleaf2 hm2 hD ⊢
      nlinarith only [hleaf2,hm2,hD]
    have hh : (2*dot m D)^2≤(u-1/4)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hplus) (show 0≤u-1/4+2*dot m D by linarith only [hminus])]
    have he : (dot m D)^2=(1-u)*k2 := by
      have hsq : k2=k^2*C53GraphGeometry.sq D := by
        simp only [k2,sq3,Pi.smul_apply,smul_eq_mul]; ring
      rw [hmD,← hD,hsq]; ring
    nlinarith only [hh,he]
  exact C53ForkScalarBridge.impossible β γ r u (d^2) (b^2) c k2 hβ hγ hr hru hδ
    hab (by positivity) hcdef hsdef hx4 hx3 (by linarith only [hslack]) h3 hk2 hbound

#print axioms exclude_fork
end C53ForkExclusion
