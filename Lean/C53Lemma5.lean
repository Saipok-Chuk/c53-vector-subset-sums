import C53CrossRealization
import C53ActualGraphFrames
import C53Nondegenerate
import C53FeasibleFamily
import Mathlib.Tactic.LinearCombination

/-! Lemma 5: forward representation on X, independently of global
maximality. The verified coordinate argument in C53CrossForward is reused
with the degeneracy bounds from the original cross.tex, lem:scalar-domain.
No graph exclusion or coverage hypothesis is used. The converse and the
full denominator reduction reuse the existing checked modules. -/
open scoped BigOperators
noncomputable section
namespace C53Lemma5
open C53Reduction C53Existence C53KKT C53ActualGraphFrames C53GraphGeometry
open C53RadialClosure C53CrossAlgebra
abbrev V := Tuple E3
set_option maxHeartbeats 8000000

private theorem sum5 {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    (∑ i,f i)=f 0+(f 1+(f 2+(f 3+f 4))) := by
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
  have h0 : x 0=0 := by nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)]
  have h1 : x 1=0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 2)]
  have h2 : x 2=0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  funext k; fin_cases k
  · exact h0
  · exact h1
  · exact h2
private theorem sq_pos' (x : V3) (hx : x≠0) : 0<C53GraphGeometry.sq x :=
  lt_of_le_of_ne (sq_nonneg' x) (Ne.symm (fun h => hx (sq_zero' x h)))
private theorem sq_smul' (t : ℝ) (x : V3) : C53GraphGeometry.sq (t • x)=t^2*C53GraphGeometry.sq x := by
  simp only [sq3,Pi.smul_apply,smul_eq_mul]; ring
private theorem dot_smul' (t : ℝ) (x y : V3) : dot x (t • y)=t*dot x y := by
  simp only [dot3,Pi.smul_apply,smul_eq_mul]; ring
private theorem sq_neg' (x : V3) : C53GraphGeometry.sq (-x)=C53GraphGeometry.sq x := by
  simp only [sq3,Pi.neg_apply,neg_mul_neg]
private theorem normraw (v : V) (i : Fin 5) : C53GraphGeometry.sq (fun k => v i k)=‖v i‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [C53GraphGeometry.sq,dot,pow_two]
private theorem pairraw (v : V) (i j : Fin 5) : C53GraphGeometry.sq ((fun k => v i k)+(fun k => v j k) : V3)=‖v i+v j‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [C53GraphGeometry.sq,dot,pow_two]
private theorem norm_le_sq (v : E3) (h : ‖v‖≤1) : ‖v‖^2≤1 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤1+‖v‖ by positivity)]

/-- Forward frame with the base columns already in nondecreasing length
order. The returned equalities retain the singleton and opposite pair
norms needed for the equality case of the X theorem. -/
theorem ordered_forward_above_threshold (v : V) (hv : v ∈ zeroBody)
    (ht : (731/200 : ℝ) < lengthSum v)
    (hcross : ∀ i j : Fin 5, i.val<2 → 2≤j.val → ‖v i+v j‖=1)
    (horder1 : ‖v 2‖≤‖v 3‖) (horder2 : ‖v 3‖≤‖v 4‖) :
    ∃ a b c p ρ : ℝ, feasible a b c p ρ ∧
      lengthSum v=radial p (a+b+c) ρ ∧
      ‖v 2‖=ρ*a ∧ ‖v 3‖=ρ*b ∧ ‖v 4‖=ρ*c ∧
      ‖v 3+v 4‖^2=ρ^2*(4-2*p-a^2) := by
  let u : Fin 5 → V3 := fun i k => v i k
  have hsum : u 0+u 1+u 2+u 3+u 4=0 := by
    funext k
    have hz := congrArg (EuclideanSpace.projₗ k) hv.1
    change (EuclideanSpace.projₗ k) (∑ i,v i)=_ at hz
    rw [map_sum,map_zero,sum5] at hz
    change u 0 k+(u 1 k+(u 2 k+(u 3 k+u 4 k)))=0 at hz
    simp only [Pi.add_apply,Pi.zero_apply]; linarith only [hz]
  have hpair (i j : Fin 5) (hi : i.val<2) (hj : 2≤j.val) : C53GraphGeometry.sq (u i+u j)=1 := by
    change C53GraphGeometry.sq ((fun k => v i k)+(fun k => v j k) : V3)=1
    rw [pairraw,hcross i j hi hj]; norm_num
  obtain ⟨w,d,x,y,z,h0,h1,h2,h3,h4,hw,hdx,hdy,hdz,hdw,hxd,hyx,hzx⟩ :=
    C53MirrorGeometry.six_cross_frame (u 0) (u 1) (u 2) (u 3) (u 4) hsum
      (hpair 0 2 (by decide) (by decide)) (hpair 1 2 (by decide) (by decide))
      (hpair 0 3 (by decide) (by decide)) (hpair 1 3 (by decide) (by decide))
      (hpair 0 4 (by decide) (by decide)) (hpair 1 4 (by decide) (by decide))
  -- Original Lemma 5: equal mirrors (d=0) give F=3.
  -- First force w=0 from the sum of the three base singleton squares.
  have hdn : d≠0 := by
    intro hd
    have hd0 : C53GraphGeometry.sq d=0 := by simp [hd,C53GraphGeometry.sq,dot]
    have hx1 : C53GraphGeometry.sq x=1 := by linarith only [hxd,hd0]
    have hy1 : C53GraphGeometry.sq y=1 := hyx.trans hx1
    have hz1 : C53GraphGeometry.sq z=1 := hzx.trans hx1
    have hsumSq : C53GraphGeometry.sq (x-w)+C53GraphGeometry.sq (y-w)+
        C53GraphGeometry.sq (z-w)=C53GraphGeometry.sq x+C53GraphGeometry.sq y+
        C53GraphGeometry.sq z+C53GraphGeometry.sq w := by
      rw [← hw]
      simp only [sq3,Pi.add_apply,Pi.sub_apply]
      ring
    have h2s := normraw v 2
    have h3s := normraw v 3
    have h4s := normraw v 4
    change C53GraphGeometry.sq (u 2)=_ at h2s
    change C53GraphGeometry.sq (u 3)=_ at h3s
    change C53GraphGeometry.sq (u 4)=_ at h4s
    rw [h2] at h2s
    rw [h3] at h3s
    rw [h4] at h4s
    have hw0 : C53GraphGeometry.sq w=0 := by
      have h2b := norm_le_sq (v 2) (hv.2.1 2)
      have h3b := norm_le_sq (v 3) (hv.2.1 3)
      have h4b := norm_le_sq (v 4) (hv.2.1 4)
      linarith only [hsumSq,h2s,h3s,h4s,hx1,hy1,hz1,h2b,h3b,h4b,sq_nonneg' w]
    have hwz := sq_zero' w hw0
    have s0 := normraw v 0
    have s1 := normraw v 1
    change C53GraphGeometry.sq (u 0)=_ at s0
    change C53GraphGeometry.sq (u 1)=_ at s1
    rw [h0,hwz,hd] at s0
    rw [h1,hwz,hd] at s1
    have hzsq : C53GraphGeometry.sq (0 : V3)=0 := by simp [C53GraphGeometry.sq,dot]
    rw [add_zero,hzsq] at s0
    rw [sub_zero,hzsq] at s1
    rw [hwz,sub_zero,hx1] at h2s
    rw [hwz,sub_zero,hy1] at h3s
    rw [hwz,sub_zero,hz1] at h4s
    have e0 : ‖v 0‖=0 := by
      simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using (congrArg Real.sqrt s0).symm
    have e1 : ‖v 1‖=0 := by
      simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using (congrArg Real.sqrt s1).symm
    have e2 : ‖v 2‖=1 := by
      simpa only [Real.sqrt_one,Real.sqrt_sq (norm_nonneg _)] using (congrArg Real.sqrt h2s).symm
    have e3 : ‖v 3‖=1 := by
      simpa only [Real.sqrt_one,Real.sqrt_sq (norm_nonneg _)] using (congrArg Real.sqrt h3s).symm
    have e4 : ‖v 4‖=1 := by
      simpa only [Real.sqrt_one,Real.sqrt_sq (norm_nonneg _)] using (congrArg Real.sqrt h4s).symm
    have hlen : lengthSum v=3 := by
      unfold lengthSum
      rw [sum5,e0,e1,e2,e3,e4]
      norm_num
    linarith only [hlen,ht]
  -- Original Lemma 5: radius zero gives F=2.
  have hxn : x≠0 := by
    intro hx
    have hx0 : C53GraphGeometry.sq x=0 := by simp [hx,C53GraphGeometry.sq,dot]
    have hyy := sq_zero' y (hyx.trans hx0)
    have hzz := sq_zero' z (hzx.trans hx0)
    have hwz : w=0 := by
      rw [← hw,hx,hyy,hzz] <;> simp
    have hd1 : C53GraphGeometry.sq d=1 := by linarith only [hxd,hx0]
    have s0 := normraw v 0
    have s1 := normraw v 1
    have s2 := normraw v 2
    have s3 := normraw v 3
    have s4 := normraw v 4
    change C53GraphGeometry.sq (u 0)=_ at s0
    change C53GraphGeometry.sq (u 1)=_ at s1
    change C53GraphGeometry.sq (u 2)=_ at s2
    change C53GraphGeometry.sq (u 3)=_ at s3
    change C53GraphGeometry.sq (u 4)=_ at s4
    have hzsq : C53GraphGeometry.sq (0 : V3)=0 := by simp [C53GraphGeometry.sq,dot]
    rw [h0,hwz,zero_add,hd1] at s0
    rw [h1,hwz,zero_sub,sq_neg',hd1] at s1
    rw [h2,hx,hwz,sub_zero,hzsq] at s2
    rw [h3,hyy,hwz,sub_zero,hzsq] at s3
    rw [h4,hzz,hwz,sub_zero,hzsq] at s4
    have e0 : ‖v 0‖=1 := by
      simpa only [Real.sqrt_one,Real.sqrt_sq (norm_nonneg _)] using (congrArg Real.sqrt s0).symm
    have e1 : ‖v 1‖=1 := by
      simpa only [Real.sqrt_one,Real.sqrt_sq (norm_nonneg _)] using (congrArg Real.sqrt s1).symm
    have e2 : ‖v 2‖=0 := by
      simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using (congrArg Real.sqrt s2).symm
    have e3 : ‖v 3‖=0 := by
      simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using (congrArg Real.sqrt s3).symm
    have e4 : ‖v 4‖=0 := by
      simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using (congrArg Real.sqrt s4).symm
    have hlen : lengthSum v=2 := by
      unfold lengthSum
      rw [sum5,e0,e1,e2,e3,e4]
      norm_num
    linarith only [hlen,ht]
  -- The centred degeneracy w=0 has F² <= 13, by Cauchy--Schwarz
  -- for the two equal mirror lengths and the three equal base lengths.
  have hwn : w≠0 := by
    intro hz0
    have s0 := normraw v 0
    have s1 := normraw v 1
    have s2 := normraw v 2
    have s3 := normraw v 3
    have s4 := normraw v 4
    change C53GraphGeometry.sq (u 0)=_ at s0
    change C53GraphGeometry.sq (u 1)=_ at s1
    change C53GraphGeometry.sq (u 2)=_ at s2
    change C53GraphGeometry.sq (u 3)=_ at s3
    change C53GraphGeometry.sq (u 4)=_ at s4
    rw [h0,hz0,zero_add] at s0
    rw [h1,hz0,zero_sub,sq_neg'] at s1
    rw [h2,hz0,sub_zero] at s2
    rw [h3,hz0,sub_zero,hyx] at s3
    rw [h4,hz0,sub_zero,hzx] at s4
    have eqnorm (a b : E3) (h : ‖a‖^2=‖b‖^2) : ‖a‖=‖b‖ := by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h
    have e1 : ‖v 1‖=‖v 0‖ := eqnorm _ _ (by linarith only [s0,s1])
    have e3 : ‖v 3‖=‖v 2‖ := eqnorm _ _ (by linarith only [s2,s3])
    have e4 : ‖v 4‖=‖v 2‖ := eqnorm _ _ (by linarith only [s2,s4])
    have he : ‖v 0‖^2+‖v 2‖^2=1 := by linarith only [s0,s2,hxd]
    have hlen : lengthSum v=2*‖v 0‖+3*‖v 2‖ := by
      unfold lengthSum
      rw [sum5,e1,e3,e4]
      ring
    have hbound : (lengthSum v)^2≤13 := by
      rw [hlen]
      nlinarith only [he,sq_nonneg (3*‖v 0‖-2*‖v 2‖)]
    nlinarith only [hbound,ht,sq_nonneg (lengthSum v-(731/200:ℝ))]
  -- A zero component is impossible above the comparison threshold.
  have hpv (i : Fin 5) : 0 < ‖v i‖ := by
    by_contra! hn
    have hz : v i = 0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    have hb := C53FeasibleFamily.zero_component_bound v hv i hz
    nlinarith only [hb,ht,sq_nonneg (lengthSum v-(731/200:ℝ))]
  let ρ := Real.sqrt (C53GraphGeometry.sq x)
  have hρ : 0<ρ := Real.sqrt_pos.2 (sq_pos' x hxn)
  have hρ2 : ρ^2=C53GraphGeometry.sq x := Real.sq_sqrt (sq_nonneg' x)
  have hwd : C53GraphGeometry.sq w+C53GraphGeometry.sq d=‖v 0‖^2 := by
    have hh := normraw v 0
    change C53GraphGeometry.sq (u 0)=_ at hh
    rw [h0] at hh
    simp only [sq3,dot3,Pi.add_apply] at hh hdw ⊢
    nlinarith only [hh,hdw]
  have hwle : C53GraphGeometry.sq w≤ρ^2 := by
    linarith only [hwd,hxd,hρ2,norm_le_sq (v 0) (hv.2.1 0)]
  let X := ρ⁻¹ • x
  let Y := ρ⁻¹ • y
  let Z := ρ⁻¹ • z
  let a := ‖v 2‖/ρ
  let b := ‖v 3‖/ρ
  let c := ‖v 4‖/ρ
  let p := a*b*c
  have ha : 0<a := div_pos (hpv 2) hρ
  have hb : 0<b := div_pos (hpv 3) hρ
  have hc : 0<c := div_pos (hpv 4) hρ
  have hp : 0<p := by dsimp [p]; positivity
  have hab : a≤b := div_le_div_of_nonneg_right horder1 hρ.le
  have hbc : b≤c := div_le_div_of_nonneg_right horder2 hρ.le
  have hX : C53GraphGeometry.sq X=1 := by dsimp [X]; rw [sq_smul',← hρ2]; field_simp [hρ.ne'] <;> ring
  have hY : C53GraphGeometry.sq Y=1 := by dsimp [Y]; rw [sq_smul',hyx,← hρ2]; field_simp [hρ.ne'] <;> ring
  have hZ : C53GraphGeometry.sq Z=1 := by dsimp [Z]; rw [sq_smul',hzx,← hρ2]; field_simp [hρ.ne'] <;> ring
  have hdX : dot d X=0 := by simp [X,dot_smul',hdx]
  have hdY : dot d Y=0 := by simp [Y,dot_smul',hdy]
  have hdZ : dot d Z=0 := by simp [Z,dot_smul',hdz]
  have h23 : C53GraphGeometry.sq (y+z)=‖v 2‖^2 := by
    have hh := normraw v 2
    change C53GraphGeometry.sq (u 2)=_ at hh
    rw [h2,← hw,show x-(x+y+z)=-(y+z) by abel,sq_neg'] at hh
    exact hh
  have h24 : C53GraphGeometry.sq (x+z)=‖v 3‖^2 := by
    have hh := normraw v 3
    change C53GraphGeometry.sq (u 3)=_ at hh
    rw [h3,← hw,show y-(x+y+z)=-(x+z) by abel,sq_neg'] at hh
    exact hh
  have h34 : C53GraphGeometry.sq (x+y)=‖v 4‖^2 := by
    have hh := normraw v 4
    change C53GraphGeometry.sq (u 4)=_ at hh
    rw [h4,← hw,show z-(x+y+z)=-(x+y) by abel,sq_neg'] at hh
    exact hh
  have hA : C53GraphGeometry.sq (Y+Z)=a^2 := by
    dsimp [Y,Z,a]; rw [← smul_add,sq_smul',h23]; ring
  have hB : C53GraphGeometry.sq (X+Z)=b^2 := by
    dsimp [X,Z,b]; rw [← smul_add,sq_smul',h24]; ring
  have hC : C53GraphGeometry.sq (X+Y)=c^2 := by
    dsimp [X,Y,c]; rw [← smul_add,sq_smul',h34]; ring
  have hW : C53GraphGeometry.sq (X+Y+Z)≤1 := by
    dsimp [X,Y,Z]; rw [← smul_add,← smul_add,hw,sq_smul']
    have hh := mul_le_mul_of_nonneg_left hwle (sq_nonneg (ρ⁻¹))
    have he : ρ⁻¹^2*ρ^2=1 := by field_simp [hρ.ne'] <;> ring
    linarith only [hh,he]
  have hs : a^2+b^2+c^2+p=4 := C53MirrorGeometry.planar_scalar_relation d X Y Z a b c hdn hdX hdY hdZ hX hY hZ ha hb hc hA hB hC hW
  have haρ : ρ*a=‖v 2‖ := by dsimp [a]; field_simp [hρ.ne'] <;> ring
  have hbρ : ρ*b=‖v 3‖ := by dsimp [b]; field_simp [hρ.ne'] <;> ring
  have hcρ : ρ*c=‖v 4‖ := by dsimp [c]; field_simp [hρ.ne'] <;> ring
  have h23' : C53GraphGeometry.sq (y+z)=ρ^2*a^2 := by rw [h23,← haρ]; ring
  have h24' : C53GraphGeometry.sq (x+z)=ρ^2*b^2 := by rw [h24,← hbρ]; ring
  have h34' : C53GraphGeometry.sq (x+y)=ρ^2*c^2 := by rw [h34,← hcρ]; ring
  have hw' : C53GraphGeometry.sq w=ρ^2*(1-p) := by
    rw [← hw]
    have hh := congrArg (fun t : ℝ => ρ^2*t) hs
    simp only [sq3,Pi.add_apply] at h23' h24' h34' hρ2 hyx hzx ⊢
    nlinarith only [h23',h24',h34',hρ2,hyx,hzx,hh]
  have hp1 : p<1 := by
    by_contra! hh
    have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ρ) (sub_nonpos.mpr hh)
    linarith only [hn,hw',sq_pos' w hwn]
  have hd' : C53GraphGeometry.sq d=1-ρ^2 := by linarith only [hxd,hρ2]
  have hnorm0 : ‖v 0‖^2=1-p*ρ^2 := by nlinarith only [hwd,hw',hd']
  have hnorm1 : ‖v 1‖^2=1-p*ρ^2 := by
    have hh := normraw v 1
    change C53GraphGeometry.sq (u 1)=_ at hh
    rw [h1] at hh
    simp only [sq3,dot3,Pi.sub_apply] at hh hdw hw' hd'
    nlinarith only [hh,hdw,hw',hd']
  have hpair34 : ‖v 3+v 4‖^2=ρ^2*(4-2*p-a^2) := by
    have hh := pairraw v 3 4
    change C53GraphGeometry.sq (u 3+u 4)=_ at hh
    rw [h3,h4,← hw] at hh
    have he : (y-(x+y+z))+(z-(x+y+z))=-(x+x+y+z) := by abel
    rw [he,sq_neg'] at hh
    have hscaled := congrArg (fun t : ℝ => ρ^2*t) hs
    simp only [sq3,Pi.add_apply] at hh h23' h24' h34' hρ2 hyx hzx
    nlinarith only [hh,h23',h24',h34',hρ2,hyx,hzx,hscaled]
  have hbound : ρ^2*denom a c p≤1 := by
    have hh1 : ρ^2*c^2≤1 := by
      have hh := norm_le_sq (v 4) (hv.2.1 4)
      rw [← hcρ] at hh
      nlinarith only [hh]
    have hh2 : ρ^2*(4-2*p-a^2)≤1 := by
      rw [← hpair34]
      exact norm_le_sq _ (hv.2.2 3 4 (by decide))
    unfold denom
    rcases le_total (c^2) (4-2*p-a^2) with hh|hh
    · rw [max_eq_right hh]; exact hh2
    · rw [max_eq_left hh]; exact hh1
  have hlen0 : ‖v 0‖=Real.sqrt (1-p*ρ^2) := by
    rw [← hnorm0,Real.sqrt_sq (norm_nonneg _)]
  have hlen1 : ‖v 1‖=Real.sqrt (1-p*ρ^2) := by
    rw [← hnorm1,Real.sqrt_sq (norm_nonneg _)]
  refine ⟨a,b,c,p,ρ,⟨ha,hab,hbc,hp,hp1,rfl,hs,hρ,hbound⟩,?_,haρ.symm,hbρ.symm,hcρ.symm,hpair34⟩
  unfold lengthSum radial
  rw [sum5,hlen0,hlen1,← haρ,← hbρ,← hcρ]
  ring

/-- The comparison family belongs to X; the six unit equations are
already in the checked coefficient table. -/
theorem family_in_cross (r : ℝ) (hr : 0≤r) (hr1 : r≤1) :
    C53FeasibleFamily.family r ∈ C53GraphLift.CrossLocus := by
  have hden : (4*(3+r):ℝ)≠0 := by linarith
  obtain ⟨h0,h1,h2,h3,h4,h01,h02,h03,h04,h12,h13,h14,h23,h24,h34⟩ := C53.squared_norm_table r
  refine ⟨C53FeasibleFamily.family_feasible r hr hr1,Equiv.refl _,?_⟩
  intro i j hi hj
  change ‖C53FeasibleFamily.embed r (C53FeasibleFamily.coeff r i)+
    C53FeasibleFamily.embed r (C53FeasibleFamily.coeff r j)‖=1
  have hsq : ‖C53FeasibleFamily.embed r (C53FeasibleFamily.coeff r i)+
    C53FeasibleFamily.embed r (C53FeasibleFamily.coeff r j)‖^2=1 := by
    rw [← C53FeasibleFamily.embed_plus,C53FeasibleFamily.norm_sq_embed r _ hr hr1]
    apply (div_eq_iff hden).2
    rw [one_mul]
    fin_cases i <;> fin_cases j
    all_goals first
      | exact False.elim ((by decide : ¬ (2 ≤ (0 : Fin 5).val)) hj)
      | exact False.elim ((by decide : ¬ (2 ≤ (1 : Fin 5).val)) hj)
      | exact False.elim ((by decide : ¬ ((2 : Fin 5).val < 2)) hi)
      | exact False.elim ((by decide : ¬ ((3 : Fin 5).val < 2)) hi)
      | exact False.elim ((by decide : ¬ ((4 : Fin 5).val < 2)) hi)
      | exact h02 | exact h03 | exact h04 | exact h12 | exact h13 | exact h14
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_one] using congrArg Real.sqrt hsq

/-- Unlike actual_threshold, this uses comparison only inside X. -/
theorem cross_threshold (v : V)
    (hm : C53.maximizes lengthSum C53GraphLift.CrossLocus v) :
    (731/200:ℝ)<lengthSum v := by
  have hf := hm.2 (C53FeasibleFamily.family (1/2)) (family_in_cross (1/2) (by norm_num) (by norm_num))
  rw [C53FeasibleFamily.family_length (1/2) (by norm_num) (by norm_num)] at hf
  have he : C53Scalar.psi (1/2)=1+(3/2:ℝ)*Real.sqrt 2+Real.sqrt (2/7) := by
    have hroot : Real.sqrt (1/2)=Real.sqrt 2/2 := by
      rw [show (1/2:ℝ)=2/(2^2) by norm_num,Real.sqrt_div (by norm_num : (0:ℝ)≤2),Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
    have hhalf : 1-(1/2:ℝ)=1/2 := by norm_num
    have hf : C53Scalar.f (1/2)=2/7 := by norm_num [C53Scalar.f]
    unfold C53Scalar.psi
    rw [hhalf,hf,hroot]
    ring
  rw [he] at hf
  exact C53Scalar.threshold_stronger.trans_le hf

/-- Permutation invariance of X, including its existential partition. -/
theorem relabel_cross (π : Equiv.Perm (Fin 5)) (v : V)
    (hv : v ∈ C53GraphLift.CrossLocus) :
    C53Nondegenerate.relabel π v ∈ C53GraphLift.CrossLocus := by
  obtain ⟨hv,σ,hσ⟩ := hv
  refine ⟨C53Nondegenerate.relabel_feasible π v hv,σ.trans π.symm,?_⟩
  intro i j hi hj
  simpa only [C53Nondegenerate.relabel,Equiv.trans_apply,Equiv.apply_symm_apply] using hσ i j hi hj

/-- Ordering the three base lengths requires only six permutations;
all of them fix the two mirror indices and preserve the partition. -/
theorem sort_base (v : V) :
    ∃ σ : Equiv.Perm (Fin 5), σ 0=0 ∧ σ 1=1 ∧
      (∀ j : Fin 5, 2≤j.val → 2≤(σ j).val) ∧
      ‖v (σ 2)‖≤‖v (σ 3)‖ ∧ ‖v (σ 3)‖≤‖v (σ 4)‖ := by
  -- A small certificate constructor; concrete index evaluations are
  -- supplied by decidability, not by symbolic sorting tactics.
  have cert (σ : Equiv.Perm (Fin 5)) (i j k : Fin 5)
      (h0 : σ 0=0) (h1 : σ 1=1)
      (hbase : ∀ t : Fin 5, 2≤t.val → 2≤(σ t).val)
      (h2 : σ 2=i) (h3 : σ 3=j) (h4 : σ 4=k)
      (hij : ‖v i‖≤‖v j‖) (hjk : ‖v j‖≤‖v k‖) :
      ∃ σ : Equiv.Perm (Fin 5), σ 0=0 ∧ σ 1=1 ∧
        (∀ t : Fin 5, 2≤t.val → 2≤(σ t).val) ∧
        ‖v (σ 2)‖≤‖v (σ 3)‖ ∧ ‖v (σ 3)‖≤‖v (σ 4)‖ := by
    refine ⟨σ,h0,h1,hbase,?_,?_⟩
    · rw [h2,h3]; exact hij
    · rw [h3,h4]; exact hjk
  rcases le_total ‖v 2‖ ‖v 3‖ with h23|h32
  · rcases le_total ‖v 3‖ ‖v 4‖ with h34|h43
    · exact cert (Equiv.refl _) 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h23 h34
    · rcases le_total ‖v 2‖ ‖v 4‖ with h24|h42
      · exact cert (Equiv.swap 3 4) 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h24 h43
      · exact cert ((Equiv.swap (2:Fin 5) 4).trans (Equiv.swap 2 3)) 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h42 h23
  · rcases le_total ‖v 2‖ ‖v 4‖ with h24|h42
    · exact cert (Equiv.swap 2 3) 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h32 h24
    · rcases le_total ‖v 3‖ ‖v 4‖ with h34|h43
      · exact cert ((Equiv.swap (2:Fin 5) 3).trans (Equiv.swap 2 4)) 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h34 h42
      · exact cert (Equiv.swap 2 4) 4 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h43 h32

/-- Full forward statement of Lemma 5 for any X maximum. The permutation
retains the actual ordered vectors and the opposite pair equality. -/
theorem forward (v : V)
    (hm : C53.maximizes lengthSum C53GraphLift.CrossLocus v) :
    ∃ (π : Equiv.Perm (Fin 5)) (a b c p ρ : ℝ),
      (∀ i j : Fin 5, i.val<2 → 2≤j.val → ‖v (π i)+v (π j)‖=1) ∧
      feasible a b c p ρ ∧ lengthSum v=radial p (a+b+c) ρ ∧
      ‖v (π 2)‖=ρ*a ∧ ‖v (π 3)‖=ρ*b ∧ ‖v (π 4)‖=ρ*c ∧
      ‖v (π 3)+v (π 4)‖^2=ρ^2*(4-2*p-a^2) := by
  obtain ⟨hv,π,hπ⟩ := hm.1
  obtain ⟨σ,hσ0,hσ1,hσbase,h23,h34⟩ := sort_base (C53Nondegenerate.relabel π v)
  let θ := σ.trans π
  let w := C53Nondegenerate.relabel θ v
  have hlen : lengthSum w=lengthSum v := C53Nondegenerate.relabel_length θ v
  have hw : w∈zeroBody := C53Nondegenerate.relabel_feasible θ v hv
  have hcross (i j : Fin 5) (hi : i.val<2) (hj : 2≤j.val) : ‖w i+w j‖=1 := by
    have hσi : (σ i).val<2 := by
      fin_cases i
      · change (σ (0 : Fin 5)).val < 2
        rw [hσ0]
        decide
      · change (σ (1 : Fin 5)).val < 2
        rw [hσ1]
        decide
      · exact False.elim ((by decide : ¬ ((2:Fin 5).val<2)) hi)
      · exact False.elim ((by decide : ¬ ((3:Fin 5).val<2)) hi)
      · exact False.elim ((by decide : ¬ ((4:Fin 5).val<2)) hi)
    exact hπ (σ i) (σ j) hσi (hσbase j hj)
  have hwt : (731/200:ℝ)<lengthSum w := by rw [hlen]; exact cross_threshold v hm
  obtain ⟨a,b,c,p,ρ,hf,hobj,h2,h3,h4,hopp⟩ :=
    ordered_forward_above_threshold w hw hwt hcross h23 h34
  exact ⟨θ,a,b,c,p,ρ,hcross,hf,hlen.symm.trans hobj,h2,h3,h4,hopp⟩

/-- Original Lemma 5, converse: every admissible scalar point is realized
by an actual vector tuple on X. This is the checked Gram realization,
not a new existence assumption. -/
theorem converse (a b c p ρ : ℝ) (hf : feasible a b c p ρ) :
    ∃ v : V, v∈C53GraphLift.CrossLocus ∧
      lengthSum v=radial p (a+b+c) ρ :=
  C53CrossRealization.realize_feasible a b c p ρ hf

#print axioms ordered_forward_above_threshold
#print axioms family_in_cross
#print axioms cross_threshold
#print axioms relabel_cross
#print axioms sort_base
#print axioms forward
#print axioms converse
#print axioms C53OrderedCurve.full_denominator
end C53Lemma5
