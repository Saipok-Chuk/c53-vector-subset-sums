import C53Lemma15Stationarity
import C53TriangleStress
import Mathlib.Tactic.LinearCombination

/-! Lemma 15, scalar estimates preceding the decreasing-radius variation.
 m=a/d. The scalar comparison is the one in triangle.tex, using the
 already verified chord bound. The actual curve is not asserted here. -/
noncomputable section
namespace C53Lemma15Scalar
open C53Reduction C53Existence C53KKT C53GraphLift C53ExactGraphInputs
open C53GraphGeometry C53GraphArcs C53ActualGraphFrames
abbrev Z := ZeroSum E3
set_option maxHeartbeats 8000000

private theorem dot3 (x y : V3) : dot x y=x 0*y 0+x 1*y 1+x 2*y 2 := by
  simp only [dot,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change x 0*y 0+(x 1*y 1+x 2*y 2)=_
  ring
private theorem sq3 (x : V3) : C53GraphGeometry.sq x=x 0*x 0+x 1*x 1+x 2*x 2 := dot3 x x
private theorem dot_symm (x y : V3) : dot x y=dot y x := by
  simp only [dot3]; ring
private theorem sq_nonneg_raw (x : V3) : 0≤C53GraphGeometry.sq x := by
  rw [sq3]
  nlinarith only [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
private theorem sq_zero_raw (x : V3) (h : C53GraphGeometry.sq x=0) : x=0 := by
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

/-- Orthogonal projection estimate. In the manuscript the axes form a
 basis, so this is equality; the inequality suffices for the estimates. -/
theorem projection_bound (W D E B : V3) (z d e c m b : ℝ)
    (hz : 0<z) (he : 0<e)
    (hW : C53GraphGeometry.sq W=z^2) (hD : C53GraphGeometry.sq D=d^2) (hE : C53GraphGeometry.sq E=e^2)
    (hWD : dot W D=0) (hWE : dot W E=0) (hDE : dot D E=0)
    (hc : dot W B=z*c) (hm : dot B D=m*d^2) (hb : dot B E=e*b) :
    c^2+m^2*d^2+b^2≤C53GraphGeometry.sq B := by
  have h := sq_nonneg_raw (B-(c/z) • W-m • D-(b/e) • E)
  have heq : C53GraphGeometry.sq (B-(c/z) • W-m • D-(b/e) • E)=C53GraphGeometry.sq B-c^2-m^2*d^2-b^2 := by
    have hex : C53GraphGeometry.sq (B-(c/z) • W-m • D-(b/e) • E)=
        C53GraphGeometry.sq B+(c/z)^2*C53GraphGeometry.sq W+m^2*C53GraphGeometry.sq D+(b/e)^2*C53GraphGeometry.sq E-
          2*(c/z)*dot W B-2*m*dot B D-2*(b/e)*dot B E+
          2*(c/z)*m*dot W D+2*(c/z)*(b/e)*dot W E+2*m*(b/e)*dot D E := by
      simp only [sq3,dot3,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hex,hW,hD,hE,hWD,hWE,hDE,hc,hm,hb]
    field_simp [hz.ne',he.ne'] <;> ring
  rw [heq] at h
  nlinarith only [h]

/-- Scalar branches in the original proof. `m=a/d`; the last conclusion
 is strict positivity of the gain in the decreasing e² direction,
 before the harmless common factor 1/2. -/
theorem scalar_gain (z d e c m b L1 L2 β : ℝ)
    (hz : 0<z) (hd : 0<d) (he : 0<e) (hc : 0<c)
    (hzmax : z≤1/2) (hβ : 0<β) (hβ1 : z<1/2 → β=1)
    (hL1 : 0<L1) (hL2 : 0<L2) (hmlo : -1≤m) (hmhi : m≤1)
    (hproj : c^2+m^2*d^2+b^2≤1/4)
    (hframe : z^2+d^2+e^2=1)
    (hsq1 : L1^2=z^2+1/4+d^2-2*z*c-2*m*d^2)
    (hsq2 : L2^2=z^2+1/4+d^2-2*z*c+2*m*d^2)
    (hstat1 : β*L1=c-z*m) (hstat2 : β*L2=c+z*m)
    (hsum : 2*d<L1+L2) (hpair : L1^2+4*z*c<1) (hcZ : z/2<c) :
    b<e ∧ -b<e ∧ 2/e<(1-m)/L1+(1+m)/L2 := by
  have hm2 : m^2≤1 := by nlinarith only [mul_nonneg (show 0≤1-m by linarith) (show 0≤1+m by linarith)]
  have hc2 : c^2≤1/4 := by nlinarith only [hproj,mul_nonneg (sq_nonneg m) (sq_nonneg d),sq_nonneg b]
  have hcmax : c≤1/2 := by
    by_contra! hn
    nlinarith only [hc2,mul_pos (sub_pos.mpr hn) (show 0<c+1/2 by linarith)]
  have hb2 : b^2≤1/4 := by nlinarith only [hproj,mul_nonneg (sq_nonneg m) (sq_nonneg d),sq_nonneg c]
  have hbcomp (h : b^2<e^2) : b<e ∧ -b<e := by
    constructor
    · by_contra! hn
      nlinarith only [h,mul_nonneg (sub_nonneg.mpr hn) (show 0≤b+e by linarith)]
    · by_contra! hn
      nlinarith only [h,mul_nonneg (show 0≤-b-e by linarith) (show 0≤-b+e by linarith)]
  by_cases hm : m=0
  · simp only [hm,mul_zero,zero_mul,sub_zero,add_zero] at hstat1 hstat2 hsq1
    have hL : L1=L2 := by
      have h := mul_eq_zero.mp (show β*(L1-L2)=0 by nlinarith only [hstat1,hstat2])
      exact sub_eq_zero.mp (h.resolve_left hβ.ne')
    have he2 : L1^2<e^2 ∧ b^2<e^2 := by
      by_cases hzlt : z<1/2
      · have hβ' := hβ1 hzlt
        have hLc : L1=c := by simpa only [hβ',one_mul] using hstat1
        have hzc : z*c≤1/4 := by
          have h := mul_nonneg (sub_nonneg.mpr hzmax) hc.le
          nlinarith only [h,hcmax]
        have hLsq : L1^2=c^2 := by rw [hLc]
        have hlow : 1/2≤e^2 := by nlinarith only [hsq1,hframe,hLsq,hzc,hc2]
        exact ⟨by nlinarith only [hlow,hc2,hLsq],by linarith only [hlow,hb2]⟩
      · have hz' : z=1/2 := by linarith
        have hc' : 1/4<c := by linarith only [hcZ,hz']
        rw [hz'] at hsq1 hframe hpair
        have hlow : 1/2<e^2 := by nlinarith only [hsq1,hframe,hpair,hc']
        have hLsq : L1^2<1/2 := by nlinarith only [hpair,hc']
        exact ⟨by linarith only [hlow,hLsq],by linarith only [hlow,hb2]⟩
    have hLe : L1<e := by
      by_contra! hn
      nlinarith only [he2.1,mul_nonneg (sub_nonneg.mpr hn) (show 0≤L1+e by positivity)]
    have hi : 1/e<1/L1 := (div_lt_div_iff₀ he hL1).2 (by linarith)
    refine ⟨(hbcomp he2.2).1,(hbcomp he2.2).2,?_⟩
    rw [hm,← hL]
    simp only [sub_zero,add_zero]
    calc
      2/e=2*(1/e) := by ring
      _ < 2*(1/L1) := by linarith only [hi]
      _ = 1/L1+1/L1 := by ring
  · have hdiff : L1^2-L2^2= -4*m*d^2 := by linarith only [hsq1,hsq2]
    have hdiff' : β^2*(L1^2-L2^2)= -4*c*z*m := by
      have h1 := congrArg (fun x : ℝ => x^2) hstat1
      have h2 := congrArg (fun x : ℝ => x^2) hstat2
      nlinarith only [h1,h2]
    have hdc : β^2*d^2=z*c := by
      have hh : m*(β^2*d^2-z*c)=0 := by
        linear_combination (β^2/4)*hdiff - (1/4:ℝ)*hdiff'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hm)
    have hcd : β*d<c := by
      have h := mul_pos hβ (sub_pos.mpr hsum)
      nlinarith only [h,hstat1,hstat2]
    have hzc : z<c := by
      have h := mul_pos (sub_pos.mpr hcd) (show 0<c+β*d by positivity)
      have h' : 0<c*(c-z) := by nlinarith only [h,hdc]
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hn))) h'
    have hzlt : z<1/2 := hzc.trans_le hcmax
    have hβ' := hβ1 hzlt
    have hd2 : d^2=z*c := by simpa [hβ'] using hdc
    have hL1' : L1=c-z*m := by simpa [hβ'] using hstat1
    have hL2' : L2=c+z*m := by simpa [hβ'] using hstat2
    have havg : 1/4=c^2+z*c-z^2+z^2*m^2 := by
      have h1 := congrArg (fun x : ℝ => x^2) hL1'
      have h2 := congrArg (fun x : ℝ => x^2) hL2'
      nlinarith only [h1,h2,hsq1,hsq2,hd2]
    have heq : e^2=4*c^2+3*z*c-5*z^2+4*z^2*m^2 := by nlinarith only [havg,hframe,hd2]
    have hbsq : b^2<c^2 := by
      have hh : 0≤z*(c-z)*m^2 := mul_nonneg (mul_nonneg hz.le (sub_nonneg.mpr hzc.le)) (sq_nonneg m)
      have hdc' := congrArg (fun x : ℝ => m^2*x) hd2
      have hzc' := mul_pos hc (sub_pos.mpr hzc)
      nlinarith only [hproj,havg,hh,hdc',hzc',sq_nonneg z]
    let k := z/c
    let t := k*m^2
    have hk : 0<k := div_pos hz hc
    have hk1 : k<1 := (div_lt_iff₀ hc).2 (by linarith)
    have ht : 0≤t := mul_nonneg hk.le (sq_nonneg m)
    have htk : t≤k := by
      dsimp [t]
      simpa using mul_le_mul_of_nonneg_left hm2 hk.le
    have hsq : (e/c)^2=4+3*k-5*k^2+4*k*t := by
      dsimp [k,t]
      calc
        (e/c)^2=e^2/c^2 := by rw [div_pow]
        _=(4*c^2+3*z*c-5*z^2+4*z^2*m^2)/c^2 := by rw [heq]
        _=_ := by field_simp [hc.ne'] <;> ring
    have ht1 : 0<1-t := by linarith
    have hkt : 0<1-k*t := by
      have h := mul_nonneg (sub_nonneg.mpr hk1.le) ht
      nlinarith only [h,ht1]
    have hratio : (1-k*t)/(1-t)<e/c := by
      have hh := C53GraphGeometry.leaves_strict_comparison k t hk hk1 ht htk
      rw [← hsq] at hh
      by_contra! hn
      have hnn : 0≤(1-k*t)/(1-t)+e/c := add_nonneg (div_nonneg hkt.le ht1.le) (div_nonneg he.le hc.le)
      nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hn) hnn]
    have hge : 1≤(1-k*t)/(1-t) := (le_div_iff₀ ht1).2 (by nlinarith only [mul_nonneg (sub_nonneg.mpr hk1.le) ht])
    have hce : c<e := by
      have h := (lt_div_iff₀ hc).1 (lt_of_le_of_lt hge hratio)
      simpa only [one_mul] using h
    have hbe := hbcomp (by nlinarith only [hbsq,mul_pos (sub_pos.mpr hce) (show 0<e+c by positivity)] : b^2<e^2)
    have hprod : L1*L2=c^2*(1-k*t) := by
      rw [hL1',hL2']
      dsimp [k,t]
      field_simp [hc.ne'] <;> ring
    have hsumfrac : (1-m)/L1+(1+m)/L2=2*(1-t)/(c*(1-k*t)) := by
      have hden : c*(1-k*t)≠0 := (mul_pos hc hkt).ne'
      calc
        _ = ((1-m)*L2+(1+m)*L1)/(L1*L2) := by field_simp [hL1.ne',hL2.ne'] <;> ring
        _ = 2*(1-t)/(c*(1-k*t)) := by
          rw [hprod,hL1',hL2']
          have hn : (1-m)*(c+z*m)+(1+m)*(c-z*m)=2*c*(1-t) := by
            dsimp [t,k]; field_simp [hc.ne'] <;> ring
          rw [hn]
          field_simp [hc.ne',hkt.ne'] <;> ring
    have hcross := (div_lt_div_iff₀ ht1 hc).1 hratio
    have hi : 1/e<(1-t)/(c*(1-k*t)) := (div_lt_div_iff₀ he (mul_pos hc hkt)).2 (by nlinarith only [hcross])
    refine ⟨hbe.1,hbe.2,?_⟩
    rw [hsumfrac]
    calc
      2/e=2*(1/e) := by ring
      _ < 2*((1-t)/(c*(1-k*t))) := by linarith only [hi]
      _ = 2*(1-t)/(c*(1-k*t)) := by ring

/-- Strict triangle inequality for the difference of the two independent
 leaf-base vectors. The equality case would produce a nonzero dependence. -/
theorem actual_length_sum (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (W D E B : V3) (d : ℝ) (hd : 0<d)
    (hD : C53GraphGeometry.sq D=d^2) (hrep : raw v=triangleTuple W D E B) :
    2*d<‖v.val 1‖+‖v.val 2‖ := by
  let L1 := ‖v.val 1‖
  let L2 := ‖v.val 2‖
  have hp := C53FeasibleFamily.positive_at_maximum v.val hm
  have h1 : 0<L1 := hp 1
  have h2 : 0<L2 := hp 2
  have hraw : raw v 1-raw v 2=(2:ℝ) • D := by
    rw [hrep]
    change (W-B+D)-(W-B-D)=(2:ℝ) • D
    funext k
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hsq : C53GraphGeometry.sq (raw v 1-raw v 2)=4*d^2 := by
    rw [hraw]
    have hh : C53GraphGeometry.sq ((2:ℝ) • D)=4*C53GraphGeometry.sq D := by
      simp only [sq3,Pi.smul_apply,smul_eq_mul]; ring
    rw [hh,hD]
  have hn : ‖v.val 1-v.val 2‖^2=4*d^2 := by
    rw [← hsq,EuclideanSpace.real_norm_sq_eq]
    simp [C53GraphGeometry.sq,dot,raw,pow_two]
  have hnorm : ‖v.val 1-v.val 2‖=2*d := by
    have hp' : 0≤‖v.val 1-v.val 2‖ := norm_nonneg _
    by_contra hne
    have hh : (‖v.val 1-v.val 2‖-2*d)*(‖v.val 1-v.val 2‖+2*d)=0 := by nlinarith only [hn]
    rcases mul_eq_zero.mp hh with h|h
    · exact hne (sub_eq_zero.mp h)
    · linarith only [h,hp',hd]
  have hle : 2*d≤L1+L2 := by
    rw [← hnorm]
    exact norm_sub_le _ _
  by_contra! hnot
  have heq : L1+L2=2*d := le_antisymm hnot hle
  have hx : C53GraphGeometry.sq (raw v 1)=L1^2 := normraw v 1
  have hy : C53GraphGeometry.sq (raw v 2)=L2^2 := normraw v 2
  have hxy : dot (raw v 1) (raw v 2)= -L1*L2 := by
    have hex : C53GraphGeometry.sq (raw v 1-raw v 2)=C53GraphGeometry.sq (raw v 1)+C53GraphGeometry.sq (raw v 2)-2*dot (raw v 1) (raw v 2) := by
      simp only [sq3,dot3,Pi.sub_apply]; ring
    have he := congrArg (fun x : ℝ => x^2) heq
    nlinarith only [hex,hsq,hx,hy,he]
  have hdep : C53GraphGeometry.sq (L2 • raw v 1+L1 • raw v 2)=0 := by
    have hex : C53GraphGeometry.sq (L2 • raw v 1+L1 • raw v 2)=L2^2*C53GraphGeometry.sq (raw v 1)+L1^2*C53GraphGeometry.sq (raw v 2)+2*L2*L1*dot (raw v 1) (raw v 2) := by
      simp only [sq3,dot3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    rw [hex,hx,hy,hxy]
    ring
  have hzero := sq_zero_raw _ hdep
  have hdep' : L2 • v.val 1+L1 • v.val 2=0 := by
    ext k
    exact congrFun hzero k
  have h := C53Nondegenerate.independent_pair v.val hm 1 2 (by decide) L2 L1 hdep'
  exact h2.ne' h.1

/-- Actual maximizer supplies all inputs of the manuscript's scalar
 comparison. The conclusion keeps the same frame for the next stage. -/
theorem actual_gain (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=leaves) :
    ∃ W D E B : V3, ∃ z d e c m b : ℝ,
      raw v=triangleTuple W D E B ∧
      dot W D=0 ∧ dot W E=0 ∧ dot D E=0 ∧
      C53GraphGeometry.sq W+C53GraphGeometry.sq D+C53GraphGeometry.sq E=1 ∧ C53GraphGeometry.sq B=1/4 ∧
      0<z ∧ 0<d ∧ 0<e ∧ C53GraphGeometry.sq W=z^2 ∧ C53GraphGeometry.sq D=d^2 ∧ C53GraphGeometry.sq E=e^2 ∧
      dot W B=z*c ∧ dot B D=m*d^2 ∧ dot B E=e*b ∧
      ‖v.val 1‖<1 ∧ ‖v.val 2‖<1 ∧
      b<e ∧ -b<e ∧
      2/e<(1-m)/‖v.val 1‖+(1+m)/‖v.val 2‖ := by
  obtain ⟨W,D,E,B,z,β,hrep,hWD,hWE,hDE,hframe,hB,hz,hz0,hW,hD,hE,hC,hstrict1,hstrict2,hβ,hβ1,hstat1,hstat2,hmlo,hmhi⟩ :=
    C53Lemma15Stationarity.actual_leaves_first_order v hm hg
  let d := Real.sqrt (C53GraphGeometry.sq D)
  let e := Real.sqrt (C53GraphGeometry.sq E)
  let c := dot W B/z
  let m := dot B D/C53GraphGeometry.sq D
  let b := dot B E/e
  have hd : 0<d := Real.sqrt_pos.2 hD
  have he : 0<e := Real.sqrt_pos.2 hE
  have hd2 : C53GraphGeometry.sq D=d^2 := (Real.sq_sqrt hD.le).symm
  have he2 : C53GraphGeometry.sq E=e^2 := (Real.sq_sqrt hE.le).symm
  have hc : dot W B=z*c := by dsimp [c]; field_simp [hz.ne'] <;> ring
  have hm' : dot B D=m*d^2 := by dsimp only [m]; rw [← hd2]; field_simp [hD.ne'] <;> ring
  have hb : dot B E=e*b := by dsimp [b]; field_simp [he.ne'] <;> ring
  have hcZ : z/2<c := by
    have h : z*(c-z/2)>0 := by nlinarith only [hW,hC,hc]
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hz.le (sub_nonpos.mpr hn))) h
  have hcpos : 0<c := by linarith only [hcZ,hz]
  have hzmax : z≤1/2 := by linarith only [hz0,hm.1.2.1 0]
  have hβ1' (h : z<1/2) : β=1 := hβ1 (by linarith only [h,hz0])
  have hmlo' : -1≤m := (le_div_iff₀ hD).2 (by simpa only [neg_one_mul] using hmlo)
  have hmhi' : m≤1 := (div_le_iff₀ hD).2 (by simpa using hmhi)
  have hproj := projection_bound W D E B z d e c m b hz he hW hd2 he2 hWD hWE hDE hc hm' hb
  rw [hB] at hproj
  have hsq1 : ‖v.val 1‖^2=z^2+1/4+d^2-2*z*c-2*m*d^2 := by
    have h := normraw v 1
    rw [hrep] at h
    change C53GraphGeometry.sq (W-B+D)=‖v.val 1‖^2 at h
    have hex : C53GraphGeometry.sq (W-B+D)=C53GraphGeometry.sq W+C53GraphGeometry.sq B+C53GraphGeometry.sq D-2*dot W B+2*dot W D-2*dot B D := by
      simp only [sq3,dot3,Pi.add_apply,Pi.sub_apply]; ring
    rw [hex,hW,hB,hd2,hc,hWD,hm'] at h
    linarith only [h]
  have hsq2 : ‖v.val 2‖^2=z^2+1/4+d^2-2*z*c+2*m*d^2 := by
    have h := normraw v 2
    rw [hrep] at h
    change C53GraphGeometry.sq (W-B-D)=‖v.val 2‖^2 at h
    have hex : C53GraphGeometry.sq (W-B-D)=C53GraphGeometry.sq W+C53GraphGeometry.sq B+C53GraphGeometry.sq D-2*dot W B-2*dot W D+2*dot B D := by
      simp only [sq3,dot3,Pi.add_apply,Pi.sub_apply]; ring
    rw [hex,hW,hB,hd2,hc,hWD,hm'] at h
    linarith only [h]
  have hpair : ‖v.val 1‖^2+4*z*c<1 := by
    have hδ := slack_positive v hm.1 0 1 (by rw [hg]; decide)
    unfold C53Slack.delta at hδ
    have h := pairraw v 0 1
    rw [hrep] at h
    change C53GraphGeometry.sq (-(2:ℝ) • W+(W-B+D))=‖v.val 0+v.val 1‖^2 at h
    have hex : C53GraphGeometry.sq (-(2:ℝ) • W+(W-B+D))=C53GraphGeometry.sq W+C53GraphGeometry.sq B+C53GraphGeometry.sq D+2*dot W B-2*dot W D-2*dot B D := by
      simp only [sq3,dot3,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply]; ring
    rw [hex,hW,hB,hd2,hc,hWD,hm'] at h
    linarith only [hδ,h,hsq1]
  have hf : z^2+d^2+e^2=1 := by simpa only [hW,hd2,he2] using hframe
  have hs := actual_length_sum v hm W D E B d hd hd2 hrep
  have hp := C53FeasibleFamily.positive_at_maximum v.val hm
  obtain ⟨hbe,hnb,hh⟩ := scalar_gain z d e c m b ‖v.val 1‖ ‖v.val 2‖ β
    hz hd he hcpos hzmax hβ hβ1' (hp 1) (hp 2) hmlo' hmhi' hproj hf hsq1 hsq2
    hstat1 hstat2 hs hpair hcZ
  exact ⟨W,D,E,B,z,d,e,c,m,b,hrep,hWD,hWE,hDE,hframe,hB,hz,hd,he,hW,hd2,he2,hc,hm',hb,hstrict1,hstrict2,hbe,hnb,hh⟩

#print axioms projection_bound
#print axioms scalar_gain
#print axioms actual_length_sum
#print axioms actual_gain
end C53Lemma15Scalar
