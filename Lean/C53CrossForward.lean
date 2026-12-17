import C53CrossRealization
import C53ActualGraphFrames
import Mathlib.Tactic.LinearCombination

/-! Lemma 5 forward representation on a canonically labeled, ordered
nondegenerate global maximizer. The converse already lives in
C53CrossRealization. This does not yet establish nondegeneracy for maxima
on X alone or the permutation that sorts the three base lengths. -/
open scoped BigOperators
noncomputable section
namespace C53CrossForward
open C53Reduction C53Existence C53KKT C53GraphGeometry C53MirrorGeometry C53RadialClosure
abbrev Z := ZeroSum E3
abbrev R3 := C53GraphGeometry.V3
set_option maxHeartbeats 4000000

private def raw (u : E3) : R3 := fun k => u k
private theorem dot3 (u v : R3) : dot u v=u 0*v 0+u 1*v 1+u 2*v 2 := by
  simp only [dot,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change u 0*v 0+(u 1*v 1+(u 2*v 2+0))=_
  ring
private theorem sq_raw (u : E3) : C53GraphGeometry.sq (raw u)=‖u‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [C53GraphGeometry.sq,dot,raw,pow_two]
private theorem sq_nonnegative (u : R3) : 0≤C53GraphGeometry.sq u := by
  rw [C53GraphGeometry.sq,dot3]
  nlinarith only [sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 2)]
private theorem sq_zero (u : R3) (h : C53GraphGeometry.sq u=0) : u=0 := by
  rw [C53GraphGeometry.sq,dot3] at h
  have h0 : (u 0)^2=0 := by nlinarith only [h,sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 2)]
  have h1 : (u 1)^2=0 := by nlinarith only [h,sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 2)]
  have h2 : (u 2)^2=0 := by nlinarith only [h,sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 2)]
  funext i
  fin_cases i
  · exact sq_eq_zero_iff.mp h0
  · exact sq_eq_zero_iff.mp h1
  · exact sq_eq_zero_iff.mp h2
private theorem sq_scale (r : ℝ) (u : R3) : C53GraphGeometry.sq (r • u)=r^2*C53GraphGeometry.sq u := by
  simp only [C53GraphGeometry.sq,dot3,Pi.smul_apply,smul_eq_mul]; ring
private theorem dot_scale_right (r : ℝ) (u v : R3) : dot u (r • v)=r*dot u v := by
  simp only [dot3,Pi.smul_apply,smul_eq_mul]; ring
private theorem sq_negative (u : R3) : C53GraphGeometry.sq (-u)=C53GraphGeometry.sq u := by
  simp only [C53GraphGeometry.sq,dot3,Pi.neg_apply]; ring
private theorem sq_add (u v : R3) : C53GraphGeometry.sq (u+v)=C53GraphGeometry.sq u+C53GraphGeometry.sq v+2*dot u v := by
  simp only [C53GraphGeometry.sq,dot3,Pi.add_apply]; ring
private theorem sq_sub (u v : R3) : C53GraphGeometry.sq (u-v)=C53GraphGeometry.sq u+C53GraphGeometry.sq v-2*dot u v := by
  simp only [C53GraphGeometry.sq,dot3,Pi.sub_apply]; ring
private theorem dot_sym (u v : R3) : dot u v=dot v u := by simp only [dot3]; ring
private theorem sum5 {A : Type*} [AddCommMonoid A] (f : Fin 5→A) :
    (∑ i,f i)=f 0+(f 1+(f 2+(f 3+f 4))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;> rfl
private theorem raw_total (v : Z) : raw (v.val 0)+raw (v.val 1)+raw (v.val 2)+raw (v.val 3)+raw (v.val 4)=0 := by
  have h : (∑ i,v.val i)=0 := v.property
  rw [sum5] at h
  funext k
  have hh := congrArg (fun u : E3 => u k) h
  simp [raw] at hh ⊢
  linarith only [hh]
private theorem raw_pair (v : Z) (i j : Fin 5) : C53GraphGeometry.sq (raw (v.val i)+raw (v.val j))=‖v.val i+v.val j‖^2 := by
  change C53GraphGeometry.sq (raw (v.val i+v.val j))=_
  exact sq_raw _
private theorem norm_sq_le_one (u : E3) (h : ‖u‖≤1) : ‖u‖^2≤1 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤1+‖u‖ by positivity)]

/-- Forward scalar reduction for a genuine global maximizer with canonical
cross pairs and ordered base lengths. All nonzero and radius hypotheses
are deduced from the already formalized nondegeneracy theorem. -/
theorem ordered_forward (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (h02 : ‖v.val 0+v.val 2‖=1) (h03 : ‖v.val 0+v.val 3‖=1) (h04 : ‖v.val 0+v.val 4‖=1)
    (h12 : ‖v.val 1+v.val 2‖=1) (h13 : ‖v.val 1+v.val 3‖=1) (h14 : ‖v.val 1+v.val 4‖=1)
    (hab : ‖v.val 2‖≤‖v.val 3‖) (hbc : ‖v.val 3‖≤‖v.val 4‖) :
    ∃ a b c p ρ : ℝ, feasible a b c p ρ ∧ lengthSum v.val=C53CrossAlgebra.radial p (a+b+c) ρ := by
  have hc (i j : Fin 5) (h : ‖v.val i+v.val j‖=1) : C53GraphGeometry.sq (raw (v.val i)+raw (v.val j))=1 := by rw [raw_pair,h]; norm_num
  obtain ⟨w,d,x,y,z,e0,e1,e2,e3,e4,ew,dx,dy,dz,dw,hdx,hy,hz⟩ := six_cross_frame
    (raw (v.val 0)) (raw (v.val 1)) (raw (v.val 2)) (raw (v.val 3)) (raw (v.val 4))
    (raw_total v) (hc 0 2 h02) (hc 1 2 h12) (hc 0 3 h03) (hc 1 3 h13) (hc 0 4 h04) (hc 1 4 h14)
  have hp := C53FeasibleFamily.positive_at_maximum v.val hm
  have hind := C53Nondegenerate.independent_pair v.val hm 0 1 (by decide)
  have hd : d≠0 := by
    intro hh
    have hv : v.val 0=v.val 1 := by
      ext k
      have h0 := congrFun e0 k
      have h1 := congrFun e1 k
      simp [raw,hh] at h0 h1
      exact h0.trans h1.symm
    have he : (1:ℝ) • v.val 0+(-1:ℝ) • v.val 1=0 := by rw [hv]; simp
    exact one_ne_zero (hind 1 (-1) he).1
  have hw : w≠0 := by
    intro hh
    have he : (1:ℝ) • v.val 0+(1:ℝ) • v.val 1=0 := by
      ext k
      have h0 := congrFun e0 k
      have h1 := congrFun e1 k
      simp [raw,hh] at h0 h1
      simp only [one_smul]
      change v.val 0 k+v.val 1 k=0
      linarith only [h0,h1]
    exact one_ne_zero (hind 1 1 he).1
  let ρ := Real.sqrt (C53GraphGeometry.sq x)
  have hρ2 : ρ^2=C53GraphGeometry.sq x := Real.sq_sqrt (sq_nonnegative x)
  have hρ : 0<ρ := by
    apply Real.sqrt_pos.2
    by_contra! hh
    have hx0 := sq_zero x (le_antisymm hh (sq_nonnegative x))
    have hy0 := sq_zero y (by rw [hy,hx0]; simp [C53GraphGeometry.sq,dot])
    have hz0 := sq_zero z (by rw [hz,hx0]; simp [C53GraphGeometry.sq,dot])
    apply hw
    rw [← ew,hx0,hy0,hz0]; simp
  have hρne : ρ≠0 := hρ.ne'
  let X := ρ⁻¹ • x
  let Y := ρ⁻¹ • y
  let Z' := ρ⁻¹ • z
  have hX : C53GraphGeometry.sq X=1 := by dsimp [X]; rw [sq_scale,← hρ2]; field_simp [hρne]
  have hY : C53GraphGeometry.sq Y=1 := by dsimp [Y]; rw [sq_scale,hy,← hρ2]; field_simp [hρne]
  have hZ : C53GraphGeometry.sq Z'=1 := by dsimp [Z']; rw [sq_scale,hz,← hρ2]; field_simp [hρne]
  have dX : dot d X=0 := by dsimp [X]; rw [dot_scale_right,dx,mul_zero]
  have dY : dot d Y=0 := by dsimp [Y]; rw [dot_scale_right,dy,mul_zero]
  have dZ : dot d Z'=0 := by dsimp [Z']; rw [dot_scale_right,dz,mul_zero]
  let a := ‖v.val 2‖/ρ
  let b := ‖v.val 3‖/ρ
  let c := ‖v.val 4‖/ρ
  let p := a*b*c
  have ha : 0<a := div_pos (hp 2) hρ
  have hb : 0<b := div_pos (hp 3) hρ
  have hc' : 0<c := div_pos (hp 4) hρ
  have hab' : a≤b := div_le_div_of_nonneg_right hab hρ.le
  have hbc' : b≤c := div_le_div_of_nonneg_right hbc hρ.le
  have nA : y+z= -raw (v.val 2) := by rw [e2,← ew]; abel
  have nB : x+z= -raw (v.val 3) := by rw [e3,← ew]; abel
  have nC : x+y= -raw (v.val 4) := by rw [e4,← ew]; abel
  have hA : C53GraphGeometry.sq (Y+Z')=a^2 := by
    dsimp [Y,Z',a]; rw [← smul_add,nA,sq_scale,sq_negative,sq_raw]; ring
  have hB : C53GraphGeometry.sq (X+Z')=b^2 := by
    dsimp [X,Z',b]; rw [← smul_add,nB,sq_scale,sq_negative,sq_raw]; ring
  have hC : C53GraphGeometry.sq (X+Y)=c^2 := by
    dsimp [X,Y,c]; rw [← smul_add,nC,sq_scale,sq_negative,sq_raw]; ring
  have hq : X+Y+Z'=ρ⁻¹ • w := by dsimp [X,Y,Z']; rw [← smul_add,← smul_add,ew]
  have hn0 : ‖v.val 0‖^2=C53GraphGeometry.sq w+C53GraphGeometry.sq d := by
    rw [← sq_raw,e0,sq_add,dot_sym w d,dw]; ring
  have hn1 : ‖v.val 1‖^2=C53GraphGeometry.sq w+C53GraphGeometry.sq d := by
    rw [← sq_raw,e1,sq_sub,dot_sym w d,dw]; ring
  have hws : C53GraphGeometry.sq w≤ρ^2 := by
    have h := norm_sq_le_one (v.val 0) (hm.1.2.1 0)
    linarith only [h,hn0,hdx,hρ2]
  have hqle : C53GraphGeometry.sq (X+Y+Z')≤1 := by
    rw [hq,sq_scale]
    have h := mul_le_mul_of_nonneg_left hws (sq_nonneg (ρ⁻¹))
    have he : (ρ⁻¹)^2*ρ^2=1 := by field_simp [hρne]
    rw [he] at h
    exact h
  have hrel : a^2+b^2+c^2+p=4 := planar_scalar_relation d X Y Z' a b c hd dX dY dZ hX hY hZ ha hb hc' hA hB hC hqle
  have hqs : C53GraphGeometry.sq (X+Y+Z')=1-p := by
    simp only [C53GraphGeometry.sq,dot3,Pi.add_apply] at hX hY hZ hA hB hC ⊢
    nlinarith only [hX,hY,hZ,hA,hB,hC,hrel]
  have hqpos : 0<C53GraphGeometry.sq (X+Y+Z') := by
    by_contra! hh
    have h0 := sq_zero (X+Y+Z') (le_antisymm hh (sq_nonnegative _))
    rw [hq] at h0
    exact hw ((smul_eq_zero.mp h0).resolve_left (inv_ne_zero hρne))
  have hp0 : 0<p := by dsimp [p]; positivity
  have hp1 : p<1 := by linarith only [hqs,hqpos]
  have hW : C53GraphGeometry.sq w=ρ^2*(1-p) := by
    rw [hq,sq_scale] at hqs
    have h := congrArg (fun t : ℝ => ρ^2*t) hqs
    have he : ρ^2*((ρ⁻¹)^2*C53GraphGeometry.sq w)=C53GraphGeometry.sq w := by field_simp [hρne]
    rw [he] at h
    exact h
  have haN : ρ*a=‖v.val 2‖ := by dsimp [a]; field_simp [hρne]
  have hbN : ρ*b=‖v.val 3‖ := by dsimp [b]; field_simp [hρne]
  have hcN : ρ*c=‖v.val 4‖ := by dsimp [c]; field_simp [hρne]
  have hcD : ρ^2*c^2≤1 := by
    have h := norm_sq_le_one (v.val 4) (hm.1.2.1 4)
    rw [← hcN,mul_pow] at h; exact h
  have hbase : C53GraphGeometry.sq (y+z)=ρ^2*a^2 := by
    rw [nA,sq_negative,sq_raw,← haN,mul_pow]
  have hp34 : C53GraphGeometry.sq (raw (v.val 3)+raw (v.val 4))=ρ^2*(4-2*p-a^2) := by
    rw [e3,e4,← ew] at ⊢
    rw [← ew] at hW
    simp only [C53GraphGeometry.sq,dot3,Pi.add_apply,Pi.sub_apply] at hbase hW hρ2 ⊢
    nlinarith only [hbase,hW,hρ2]
  have hpD : ρ^2*(4-2*p-a^2)≤1 := by
    rw [← hp34,raw_pair]
    exact norm_sq_le_one _ (hm.1.2.2 3 4 (by decide))
  have hD : ρ^2*denom a c p≤1 := by
    unfold denom
    rcases le_total (c^2) (4-2*p-a^2) with hh|hh
    · rw [max_eq_right hh]; exact hpD
    · rw [max_eq_left hh]; exact hcD
  have hn : ‖v.val 0‖^2=1-p*ρ^2 := by nlinarith only [hn0,hW,hρ2,hdx]
  have hn' : ‖v.val 1‖^2=1-p*ρ^2 := by linarith only [hn,hn0,hn1]
  have h0 := congrArg Real.sqrt hn
  have h1 := congrArg Real.sqrt hn'
  rw [Real.sqrt_sq (norm_nonneg _)] at h0 h1
  refine ⟨a,b,c,p,ρ,⟨ha,hab',hbc',hp0,hp1,rfl,hrel,hρ,hD⟩,?_⟩
  unfold lengthSum C53CrossAlgebra.radial
  rw [sum5,h0,h1,← haN,← hbN,← hcN]
  ring

/-- Once a genuine global maximum is represented, converse realization
makes its scalar parameters a genuine scalar maximum. -/
theorem scalar_max_from_representation (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (a b c p ρ : ℝ) (hf : feasible a b c p ρ)
    (he : lengthSum v.val=C53CrossAlgebra.radial p (a+b+c) ρ) : scalarMax a b c p ρ := by
  refine ⟨hf,?_⟩
  intro A B C P R h
  obtain ⟨u,hu,huL⟩ := C53CrossRealization.realize_feasible A B C P R h
  rw [← huL,← he]
  exact hm.2 u hu.1

#print axioms ordered_forward
#print axioms scalar_max_from_representation
end C53CrossForward
