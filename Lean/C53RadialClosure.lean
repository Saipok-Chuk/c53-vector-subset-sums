import C53RadialEndpoint
import Mathlib.Tactic.FunProp

/-! Paper Lemma 6 on the exact scalar feasible domain. The two local
competitors are constructed explicitly; no derivative or local maximum
assumption is imported as an axiom. Transferring this result to X still
requires the two-way geometric representation of Lemma 5. -/
noncomputable section
open Filter Set
open scoped Topology
namespace C53RadialClosure
set_option maxHeartbeats 2000000
open C53CrossAlgebra C53Radial C53OrderedCurve C53RadialEndpoint

def denom (a c p : ℝ) : ℝ := max (c^2) (4-2*p-a^2)
def feasible (a b c p r : ℝ) : Prop :=
  0<a ∧ a≤b ∧ b≤c ∧ 0<p ∧ p<1 ∧ a*b*c=p ∧
  a^2+b^2+c^2+p=4 ∧ 0<r ∧ r^2*denom a c p≤1

def scalarMax (a b c p r : ℝ) : Prop := feasible a b c p r ∧
  ∀ A B C P R : ℝ, feasible A B C P R → radial P (A+B+C) R≤radial p (a+b+c) r

private theorem sq_order {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (h : x^2≤y^2) : x≤y := by
  by_contra! hn
  nlinarith only [h,mul_pos (sub_pos.mpr hn) (show 0<x+y by linarith)]

private theorem sq_eq {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (h : x^2=y^2) : x=y :=
  le_antisymm (sq_order hx hy h.le) (sq_order hy hx h.ge)

private theorem near_right (b : ℝ) (P : ℝ → Prop) (h : ∀ᶠ x in 𝓝 b, P x) :
    ∃ x, b<x ∧ P x := by
  obtain ⟨ε,hε,hP⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨b+ε/2,by linarith, hP ?_⟩
  rw [Real.dist_eq,show b+ε/2-b=ε/2 by ring,abs_of_pos (show 0<ε/2 by linarith)]
  linarith

private theorem near_left (b : ℝ) (P : ℝ → Prop) (h : ∀ᶠ x in 𝓝 b, P x) :
    ∃ x, x<b ∧ P x := by
  obtain ⟨ε,hε,hP⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨b-ε/2,by linarith,hP ?_⟩
  rw [Real.dist_eq,show b-ε/2-b= -(ε/2) by ring,abs_neg,abs_of_pos (show 0<ε/2 by linarith)]
  linarith

private def discriminant (p b : ℝ) := (4-p-b^2)^2-4*(p/b)^2
private def lowSq (p b : ℝ) := (4-p-b^2-Real.sqrt (discriminant p b))/2
private def highSq (p b : ℝ) := (4-p-b^2+Real.sqrt (discriminant p b))/2

/-- A genuinely feasible nearby triple at fixed p and radius. -/
theorem interior_competitor (a b c p r : ℝ) (hf : feasible a b c p r)
    (hab : a<b) (hbc : b<c) (hm : r^2*denom a c p<1) :
    ∃ A B C, feasible A B C p r ∧ a+b+c<A+B+C := by
  obtain ⟨ha,_,_,hp,hp1,hprod,hs,hr,_⟩ := hf
  have hb : 0<b := ha.trans hab
  have hc : 0<c := hb.trans hbc
  have hac : p/b=a*c := (div_eq_iff hb.ne').2 (by nlinarith only [hprod])
  have hdisc : discriminant p b=(c^2-a^2)^2 := by
    unfold discriminant
    rw [hac,show 4-p-b^2=a^2+c^2 by linarith only [hs]]
    ring
  have hdif : 0<c^2-a^2 := by
    nlinarith only [mul_pos (sub_pos.mpr (hab.trans hbc)) (show 0<c+a by linarith)]
  have hd : 0<discriminant p b := by rw [hdisc]; positivity
  have hroot : Real.sqrt (discriminant p b)=c^2-a^2 := by
    rw [hdisc,Real.sqrt_sq_eq_abs,abs_of_pos hdif]
  have hlo : lowSq p b=a^2 := by unfold lowSq; rw [hroot]; linarith only [hs]
  have hhi : highSq p b=c^2 := by unfold highSq; rw [hroot]; linarith only [hs]
  have cb : ContinuousAt (fun x : ℝ => x^2) b := continuousAt_id.pow 2
  have cbase : ContinuousAt (fun x : ℝ => 4-p-x^2) b := continuousAt_const.sub cb
  have cdiv : ContinuousAt (fun x : ℝ => p/x) b := continuousAt_const.div continuousAt_id hb.ne'
  have cdisc : ContinuousAt (discriminant p) b := by
    unfold discriminant
    exact (cbase.pow 2).sub (continuousAt_const.mul (cdiv.pow 2))
  have csqrt : ContinuousAt (fun x : ℝ => Real.sqrt (discriminant p x)) b :=
    Real.continuous_sqrt.continuousAt.comp cdisc
  have clo : ContinuousAt (lowSq p) b := by
    unfold lowSq
    exact (cbase.sub csqrt).div continuousAt_const (by norm_num)
  have chi : ContinuousAt (highSq p) b := by
    unfold highSq
    exact (cbase.add csqrt).div continuousAt_const (by norm_num)
  have cm : ContinuousAt (fun x => r^2*max (highSq p x) (4-2*p-lowSq p x)) b := by
    exact continuousAt_const.mul (chi.max (continuousAt_const.sub clo))
  have h1 : ∀ᶠ x : ℝ in 𝓝 b, 0<x := Ioi_mem_nhds hb
  have h2 : ∀ᶠ x in 𝓝 b, 0<discriminant p x := cdisc.tendsto.eventually (Ioi_mem_nhds hd)
  have h3 : ∀ᶠ x in 𝓝 b, 0<lowSq p x := clo.tendsto.eventually (Ioi_mem_nhds (by rw [hlo]; positivity))
  have h4 : ∀ᶠ x in 𝓝 b, lowSq p x<x^2 := by
    have h : 0<b^2-lowSq p b := by
      rw [hlo]; nlinarith only [mul_pos (sub_pos.mpr hab) (show 0<b+a by linarith)]
    filter_upwards [(cb.sub clo).tendsto.eventually (Ioi_mem_nhds h)] with x hx
    exact sub_pos.mp hx
  have h5 : ∀ᶠ x in 𝓝 b, x^2<highSq p x := by
    have h : 0<highSq p b-b^2 := by
      rw [hhi]; nlinarith only [mul_pos (sub_pos.mpr hbc) (show 0<c+b by linarith)]
    filter_upwards [(chi.sub cb).tendsto.eventually (Ioi_mem_nhds h)] with x hx
    exact sub_pos.mp hx
  have h6 : ∀ᶠ x in 𝓝 b, r^2*max (highSq p x) (4-2*p-lowSq p x)<1 := by
    have hval : r^2*max (highSq p b) (4-2*p-lowSq p b)<1 := by
      rw [hhi,hlo]
      exact hm
    have hev : ∀ᶠ y : ℝ in 𝓝 (r^2*max (highSq p b) (4-2*p-lowSq p b)), y<1 := Iio_mem_nhds hval
    exact cm.tendsto.eventually hev
  have hev : ∀ᶠ x in 𝓝 b, 0<x ∧ 0<discriminant p x ∧ 0<lowSq p x ∧
      lowSq p x<x^2 ∧ x^2<highSq p x ∧ r^2*max (highSq p x) (4-2*p-lowSq p x)<1 := by
    filter_upwards [h1,h2,h3,h4,h5,h6] with x h1 h2 h3 h4 h5 h6
    exact ⟨h1,h2,h3,h4,h5,h6⟩
  obtain ⟨B,hbB,hB,hdB,hloB,hlB,hhB,hmB⟩ := near_right b _ hev
  let A := Real.sqrt (lowSq p B)
  let C := Real.sqrt (highSq p B)
  have hA : 0<A := Real.sqrt_pos.2 hloB
  have hC : 0<C := Real.sqrt_pos.2 (lt_of_le_of_lt (sq_nonneg B) hhB)
  have hA2 : A^2=lowSq p B := Real.sq_sqrt hloB.le
  have hC2 : C^2=highSq p B := Real.sq_sqrt (by linarith only [sq_nonneg B,hhB])
  have hAB : A≤B := sq_order hA.le hB.le (by linarith only [hA2,hlB])
  have hBC : B≤C := sq_order hB.le hC.le (by linarith only [hC2,hhB])
  have hsum : A^2+B^2+C^2+p=4 := by rw [hA2,hC2]; unfold lowSq highSq; ring
  have hroots : lowSq p B*highSq p B=(p/B)^2 := by
    calc
      lowSq p B * highSq p B = ((4-p-B^2)^2-(Real.sqrt (discriminant p B))^2)/4 := by
        unfold lowSq highSq
        ring
      _ = (p/B)^2 := by
        rw [Real.sq_sqrt hdB.le]
        unfold discriminant
        ring
  have hprod' : A*B*C=p := by
    apply sq_eq (by positivity) hp.le
    calc
      (A*B*C)^2=B^2*(A^2*C^2) := by ring
      _=B^2*(p/B)^2 := by rw [hA2,hC2,hroots]
      _=p^2 := by field_simp [hB.ne']
  refine ⟨A,B,C,⟨hA,hAB,hBC,hp,hp1,hprod',hsum,hr,?_⟩,?_⟩
  · unfold denom; rw [hC2,hA2]; exact hmB.le
  · exact length_sum_strict a b c A B C p ha hab.le hbc.le hA hAB hBC hp hprod hprod' hs hsum hbB

/-- Stationary value attained on the repeated-root branch. -/
private theorem stationary_value (p L : ℝ) (hp : 0<p) (hL : 0<L) :
    (radial p L (stationary p L))^2=4+L^2/p := by
  obtain ⟨_,h1,h2⟩ := stationary_properties p L hp hL
  have he := radial_deficit p L (stationary p L) hp h1.le
  rw [show L*Real.sqrt (1-p*(stationary p L)^2)-2*p*stationary p L=0 by linarith only [h2]] at he
  have hzero : 4+L^2/p-(radial p L (stationary p L))^2=0 :=
    (mul_eq_zero.mp (by simpa using he)).resolve_left hp.ne'
  linarith only [hzero]

/-- Actual feasible competitor on the repeated-largest-root branch. -/
theorem repeated_competitor (a b p r : ℝ) (hf : feasible a b b p r)
    (hm : r^2*denom a b p<1) (hrstat : r=stationary p (a+2*b)) :
    ∃ A B P R, feasible A B B P R ∧ radial p (a+2*b) r<radial P (A+2*B) R := by
  obtain ⟨ha,hab,_,hp,hp1,hprod,hs,hr,_⟩ := hf
  have hb : 0<b := ha.trans_le hab
  obtain ⟨ha1,hb2⟩ := repeated_root a b p ha hab hp1 hprod (by linarith only [hs])
  let B (x : ℝ) := Real.sqrt (2-x)
  let P (x : ℝ) := x*(2-x)
  let R (x : ℝ) := stationary (P x) (x+2*B x)
  have hBa : B a=b := by dsimp [B]; rw [← hb2,Real.sqrt_sq_eq_abs,abs_of_pos hb]
  have hPa : P a=p := by dsimp [P]; nlinarith only [congrArg (fun t : ℝ => a*t) hb2,hprod]
  have hRa : R a=r := by dsimp [R]; rw [hPa,hBa,← hrstat]
  have hden : 0<P a*((a+2*B a)^2+4*P a) := by rw [hPa,hBa]; positivity
  have cR : ContinuousAt R a := by
    unfold R stationary P B
    fun_prop (disch := first | exact (Real.sqrt_pos.2 hden).ne' | positivity)
  have cB : ContinuousAt B a := by unfold B; fun_prop
  have cP : ContinuousAt P a := by unfold P; fun_prop
  have cM : ContinuousAt (fun x => (R x)^2*denom x (B x) (P x)) a := by
    unfold denom
    exact (cR.pow 2).mul ((cB.pow 2).max ((continuousAt_const.sub (continuousAt_const.mul cP)).sub (continuousAt_id.pow 2)))
  have hM : ∀ᶠ x in 𝓝 a, (R x)^2*denom x (B x) (P x)<1 := by
    have hval : (R a)^2*denom a (B a) (P a)<1 := by
      rw [hRa,hBa,hPa]; exact hm
    have hev : ∀ᶠ y : ℝ in 𝓝 ((R a)^2*denom a (B a) (P a)), y<1 := Iio_mem_nhds hval
    exact cM.tendsto.eventually hev
  have h0 : ∀ᶠ x in 𝓝 a, 0<x := Ioi_mem_nhds ha
  obtain ⟨A,hAa,hA,hmA⟩ := near_left a _ (h0.and hM)
  have hA1 : A<1 := hAa.trans ha1
  have hB : 0<B A := Real.sqrt_pos.2 (by linarith)
  have hB2 : (B A)^2=2-A := Real.sq_sqrt (by linarith)
  have hAB : A≤B A := by
    apply sq_order hA.le hB.le
    nlinarith only [hB2,mul_nonneg (show 0≤1-A by linarith) (show 0≤A+2 by linarith)]
  have hP : 0<P A := by
    change 0 < A*(2-A)
    exact mul_pos hA (by linarith only [hA1])
  have hP1 : P A<1 := by dsimp [P]; nlinarith only [sq_pos_of_pos (show 0<1-A by linarith)]
  have hprodA : A*B A*B A=P A := by dsimp [P]; nlinarith only [congrArg (fun t : ℝ => A*t) hB2]
  have hsumA : A^2+(B A)^2+(B A)^2+P A=4 := by dsimp [P]; nlinarith only [hB2]
  have hR : 0<R A := (stationary_properties (P A) (A+2*B A) hP (by positivity)).1
  refine ⟨A,B A,P A,R A,⟨hA,hAB,le_rfl,hP,hP1,hprodA,hsumA,hR,hmA.le⟩,?_⟩
  have ho := stationary_value p (a+2*b) hp (by positivity)
  rw [← hrstat,stationarySq_formula a b p ha hb hp hb2 hprod.symm] at ho
  have hnew := stationary_value (P A) (A+2*B A) hP (by positivity)
  rw [stationarySq_formula A (B A) (P A) hA hB hP hB2 hprodA.symm] at hnew
  have hslt := stationarySq_strictAnti A a hA hAa ha1
  by_contra! hn
  have hnon : 0≤radial (P A) (A+2*B A) (R A) := by unfold radial; positivity
  have hold : 0≤radial p (a+2*b) r := by unfold radial; positivity
  have hbad := mul_nonneg (sub_nonneg.mpr hn) (add_nonneg hold hnon)
  change (radial (P A) (A+2*B A) (R A))^2=stationarySq A at hnew
  nlinarith only [hbad,ho,hnew,hslt]

/-- Lemma 6: both saturation conclusions, on the scalar domain. -/
theorem scalar_saturation (a b c p r : ℝ) (hm : scalarMax a b c p r) :
    p≤b^2 ∧ r^2*denom a c p=1 := by
  obtain ⟨hf,hmax⟩ := hm
  have hf_copy := hf
  obtain ⟨ha,hab,hbc,hp,hp1,hprod,hs,hr,hmargin⟩ := hf
  have hb : 0<b := ha.trans_le hab
  have hc : 0<c := hb.trans_le hbc
  have hL : 0<a+b+c := by positivity
  have hbp : p≤b^2 := by
    by_contra! h
    obtain ⟨A,B,C,hA,hAB,hBC,hP,hS,_,hbetter,hD⟩ := crossing_improves a b c p ha hab hbc hp hp1 hprod hs h
    have hnew : feasible A B C p r := ⟨hA,hAB,hBC,hp,hp1,hP,hS,hr,
      (mul_le_mul_of_nonneg_left hD (sq_nonneg r)).trans hmargin⟩
    have hcontra := hmax A B C p r hnew
    unfold radial at hcontra
    nlinarith only [hcontra,mul_pos hr (sub_pos.mpr hbetter)]
  refine ⟨hbp,?_⟩
  by_contra hne
  have hstrict := lt_of_le_of_ne hmargin hne
  have hD : 1<denom a c p := denominator_gt_one a b c p ha.le hab hbc hp1 hs
  have hD0 : 0<denom a c p := by linarith
  let R := 1/Real.sqrt (denom a c p)
  have hR : 0<R := div_pos (by norm_num) (Real.sqrt_pos.2 hD0)
  have hR2 : R^2*denom a c p=1 := by
    dsimp [R]; rw [div_pow,Real.sq_sqrt hD0.le]; field_simp [hD0.ne']
  have hrR : r<R := by
    by_contra! h
    have hsq := mul_nonneg (sub_nonneg.mpr h) (show 0≤r+R by positivity)
    have hmul := mul_nonneg hD0.le (show 0≤r^2-R^2 by nlinarith only [hsq])
    nlinarith only [hmul,hstrict,hR2]
  have hpR : p*R^2≤1 := by
    have h := mul_nonneg (show 0≤denom a c p-p by linarith) (sq_nonneg R)
    nlinarith only [h,hR2]
  have hopt := radial_unique_max p (a+b+c) R hp hL hR.le hpR
  let s := min R (stationary p (a+b+c))
  have hs0 : 0<s := lt_min hR (stationary_properties p (a+b+c) hp hL).1
  have hsR : s≤R := min_le_left _ _
  have hsm : s^2*denom a c p≤1 := by
    have hsq := mul_nonneg (sub_nonneg.mpr hsR) (show 0≤R+s by positivity)
    have hmul := mul_nonneg hD0.le (show 0≤R^2-s^2 by nlinarith only [hsq])
    nlinarith only [hmul,hR2]
  have hrs : r=s := by
    by_contra hn
    exact (not_lt_of_ge (hmax a b c p s ⟨ha,hab,hbc,hp,hp1,hprod,hs,hs0,hsm⟩)) (hopt.2 r hr.le hrR.le hn)
  have hrstat : r=stationary p (a+b+c) := by
    rw [hrs]; apply min_eq_right
    by_contra! h
    have he : s=R := min_eq_left h.le
    rw [hrs,he] at hrR
    exact (lt_irrefl R) hrR
  rcases lt_or_eq_of_le hbc with hbcl|hbce
  · have habl : a<b := by
      rcases lt_or_eq_of_le hab with h|h
      · exact h
      · subst b
        exfalso
        have hc1 : c≤1 := by
          by_contra! hh
          nlinarith only [hbp,hprod,mul_pos (sq_pos_of_pos ha) (sub_pos.mpr hh)]
        have ha1 : a≤1 := hbc.trans hc1
        have hsa := mul_nonneg (sub_nonneg.mpr ha1) (show 0≤1+a by positivity)
        have hsc := mul_nonneg (sub_nonneg.mpr hc1) (show 0≤1+c by positivity)
        nlinarith only [hs,hp1,hsa,hsc]
    obtain ⟨A,B,C,hnew,hbetter⟩ := interior_competitor a b c p r hf_copy habl hbcl hstrict
    have hcontra := hmax A B C p r hnew
    unfold radial at hcontra
    nlinarith only [hcontra,mul_pos hr (sub_pos.mpr hbetter)]
  · subst c
    have hrstat' : r=stationary p (a+2*b) := by rw [← show a+b+b=a+2*b by ring]; exact hrstat
    obtain ⟨A,B,P,R,hnew,hbetter⟩ := repeated_competitor a b p r hf_copy hstrict hrstat'
    have hcontra := hmax A B B P R hnew
    rw [show A+B+B=A+2*B by ring,show a+b+b=a+2*b by ring] at hcontra
    exact (not_lt_of_ge hcontra) hbetter

#print axioms interior_competitor
#print axioms repeated_competitor
#print axioms scalar_saturation
end C53RadialClosure
