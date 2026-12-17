import C53MirrorGeometry
import C53RadialClosure
import C53GraphLift
import C53FeasibleFamily
import Mathlib.Tactic.LinearCombination

/-! Converse direction of paper Lemma 5: every feasible ordered scalar
triple and radius has an actual Euclidean five-vector representative.
This module does not assert the forward representation for every maximum. -/
open scoped BigOperators
noncomputable section
namespace C53CrossRealization
open C53Reduction C53Existence C53GraphGeometry C53MirrorGeometry
open C53RadialClosure C53CrossAlgebra

private theorem norm_sq_raw (x : V3) : ‖(WithLp.toLp 2 x : E3)‖^2=C53GraphGeometry.sq x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [C53GraphGeometry.sq,dot,pow_two]

private theorem norm_of_sq (v : E3) (t : ℝ) (ht : 0≤t) (h : ‖v‖^2=t^2) : ‖v‖=t := by
  simpa only [Real.sqrt_sq (norm_nonneg v),Real.sqrt_sq ht] using congrArg Real.sqrt h

private theorem norm_bound (v : E3) (h : ‖v‖^2≤1) : ‖v‖≤1 := by
  by_contra! hh
  nlinarith only [h,mul_pos (sub_pos.mpr hh) (show 0<‖v‖+1 by positivity)]

/-- Normalize finite sums to numeral indices before rewriting. -/
private theorem sum5_numerals {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4)))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;> rfl

/-- Normalize coordinate indices before polynomial normalization. -/
private theorem dot_coordinates (u v : V3) :
    dot u v = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change u 0*v 0 + (u 1*v 1 + (u 2*v 2 + 0)) = _
  ring

private def rawTuple (x y z d : V3) : Fin 5 → V3 :=
  ![x+y+z+d,x+y+z-d,-(y+z),-(x+z),-(x+y)]

set_option maxHeartbeats 4000000

/-- The fifteen norm squares of the scaled planar frame in Lemma 5.
The scalar relation is multiplied by the square of the radius before
normalizing the polynomial identities. -/
private theorem frame_table (x y z d : V3) (a b c p ρ : ℝ)
    (hs : a^2+b^2+c^2+p=4)
    (hx : C53GraphGeometry.sq x=ρ^2) (hy : C53GraphGeometry.sq y=ρ^2) (hz : C53GraphGeometry.sq z=ρ^2)
    (hxy : dot x y=ρ^2*(c^2-2)/2) (hxz : dot x z=ρ^2*(b^2-2)/2)
    (hyz : dot y z=ρ^2*(a^2-2)/2)
    (hd : C53GraphGeometry.sq d=1-ρ^2) (hdx : dot x d=0) (hdy : dot y d=0) (hdz : dot z d=0) :
    let v := rawTuple x y z d
    C53GraphGeometry.sq (v 0)=1-p*ρ^2 ∧ C53GraphGeometry.sq (v 1)=1-p*ρ^2 ∧
    C53GraphGeometry.sq (v 2)=ρ^2*a^2 ∧ C53GraphGeometry.sq (v 3)=ρ^2*b^2 ∧ C53GraphGeometry.sq (v 4)=ρ^2*c^2 ∧
    C53GraphGeometry.sq (v 0+v 1)=4*ρ^2*(1-p) ∧
    C53GraphGeometry.sq (v 0+v 2)=1 ∧ C53GraphGeometry.sq (v 0+v 3)=1 ∧ C53GraphGeometry.sq (v 0+v 4)=1 ∧
    C53GraphGeometry.sq (v 1+v 2)=1 ∧ C53GraphGeometry.sq (v 1+v 3)=1 ∧ C53GraphGeometry.sq (v 1+v 4)=1 ∧
    C53GraphGeometry.sq (v 2+v 3)=ρ^2*(4-2*p-c^2) ∧
    C53GraphGeometry.sq (v 2+v 4)=ρ^2*(4-2*p-b^2) ∧ C53GraphGeometry.sq (v 3+v 4)=ρ^2*(4-2*p-a^2) := by
  have hscaled : ρ^2*(a^2+b^2+c^2+p)=ρ^2*4 := congrArg (fun t : ℝ => ρ^2*t) hs
  dsimp only
  simp only [C53GraphGeometry.sq,dot_coordinates] at hx hy hz hxy hxz hyz hd hdx hdy hdz
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [rawTuple,C53GraphGeometry.sq,dot_coordinates,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]
  · linear_combination hx + hy + hz + 2*hxy + 2*hxz + 2*hyz + hd + 2*hdx + 2*hdy + 2*hdz + hscaled
  · linear_combination hx + hy + hz + 2*hxy + 2*hxz + 2*hyz + hd - 2*hdx - 2*hdy - 2*hdz + hscaled
  · linear_combination hy + hz + 2*hyz
  · linear_combination hx + hz + 2*hxz
  · linear_combination hx + hy + 2*hxy
  · linear_combination 4*hx + 4*hy + 4*hz + 8*hxy + 8*hxz + 8*hyz + 4*hscaled
  · linear_combination hx + hd + 2*hdx
  · linear_combination hy + hd + 2*hdy
  · linear_combination hz + hd + 2*hdz
  · linear_combination hx + hd - 2*hdx
  · linear_combination hy + hd - 2*hdy
  · linear_combination hz + hd - 2*hdz
  · linear_combination hx + hy + 4*hz + 2*hxy + 4*hxz + 4*hyz + 2*hscaled
  · linear_combination hx + 4*hy + hz + 4*hxy + 2*hxz + 4*hyz + 2*hscaled
  · linear_combination 4*hx + hy + hz + 4*hxy + 4*hxz + 2*hyz + 2*hscaled

/-- Assemble the singleton and pair bounds for an abstract tuple.
The finite cases are discharged in index order, without searching among
inequalities involving the concrete coordinate realization. -/
private theorem zeroBody_of_table (v : Tuple E3) (ht : total v = 0)
    (b0 : ‖v 0‖ ≤ 1) (b1 : ‖v 1‖ ≤ 1) (b2 : ‖v 2‖ ≤ 1)
    (b3 : ‖v 3‖ ≤ 1) (b4 : ‖v 4‖ ≤ 1)
    (b01 : ‖v 0 + v 1‖ ≤ 1) (b02 : ‖v 0 + v 2‖ ≤ 1)
    (b03 : ‖v 0 + v 3‖ ≤ 1) (b04 : ‖v 0 + v 4‖ ≤ 1)
    (b12 : ‖v 1 + v 2‖ ≤ 1) (b13 : ‖v 1 + v 3‖ ≤ 1)
    (b14 : ‖v 1 + v 4‖ ≤ 1) (b23 : ‖v 2 + v 3‖ ≤ 1)
    (b24 : ‖v 2 + v 4‖ ≤ 1) (b34 : ‖v 3 + v 4‖ ≤ 1) : v ∈ zeroBody := by
  refine ⟨ht, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact b0
    · exact b1
    · exact b2
    · exact b3
    · exact b4
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact b01
    · exact b02
    · exact b03
    · exact b04
    · change ‖v 1 + v 0‖ ≤ 1
      calc
        ‖v 1 + v 0‖ = ‖v 0 + v 1‖ := congrArg norm (add_comm (v 1) (v 0))
        _ ≤ 1 := b01
    · exact (hij rfl).elim
    · exact b12
    · exact b13
    · exact b14
    · change ‖v 2 + v 0‖ ≤ 1
      calc
        ‖v 2 + v 0‖ = ‖v 0 + v 2‖ := congrArg norm (add_comm (v 2) (v 0))
        _ ≤ 1 := b02
    · change ‖v 2 + v 1‖ ≤ 1
      calc
        ‖v 2 + v 1‖ = ‖v 1 + v 2‖ := congrArg norm (add_comm (v 2) (v 1))
        _ ≤ 1 := b12
    · exact (hij rfl).elim
    · exact b23
    · exact b24
    · change ‖v 3 + v 0‖ ≤ 1
      calc
        ‖v 3 + v 0‖ = ‖v 0 + v 3‖ := congrArg norm (add_comm (v 3) (v 0))
        _ ≤ 1 := b03
    · change ‖v 3 + v 1‖ ≤ 1
      calc
        ‖v 3 + v 1‖ = ‖v 1 + v 3‖ := congrArg norm (add_comm (v 3) (v 1))
        _ ≤ 1 := b13
    · change ‖v 3 + v 2‖ ≤ 1
      calc
        ‖v 3 + v 2‖ = ‖v 2 + v 3‖ := congrArg norm (add_comm (v 3) (v 2))
        _ ≤ 1 := b23
    · exact (hij rfl).elim
    · exact b34
    · change ‖v 4 + v 0‖ ≤ 1
      calc
        ‖v 4 + v 0‖ = ‖v 0 + v 4‖ := congrArg norm (add_comm (v 4) (v 0))
        _ ≤ 1 := b04
    · change ‖v 4 + v 1‖ ≤ 1
      calc
        ‖v 4 + v 1‖ = ‖v 1 + v 4‖ := congrArg norm (add_comm (v 4) (v 1))
        _ ≤ 1 := b14
    · change ‖v 4 + v 2‖ ≤ 1
      calc
        ‖v 4 + v 2‖ = ‖v 2 + v 4‖ := congrArg norm (add_comm (v 4) (v 2))
        _ ≤ 1 := b24
    · change ‖v 4 + v 3‖ ≤ 1
      calc
        ‖v 4 + v 3‖ = ‖v 3 + v 4‖ := congrArg norm (add_comm (v 4) (v 3))
        _ ≤ 1 := b34
    · exact (hij rfl).elim

/-- Assemble the six cross-pair equalities on an abstract tuple. -/
private theorem crossLocus_of_table (v : Tuple E3) (hv : v ∈ zeroBody)
    (c02 : ‖v 0 + v 2‖ = 1) (c03 : ‖v 0 + v 3‖ = 1)
    (c04 : ‖v 0 + v 4‖ = 1) (c12 : ‖v 1 + v 2‖ = 1)
    (c13 : ‖v 1 + v 3‖ = 1) (c14 : ‖v 1 + v 4‖ = 1) :
    v ∈ C53GraphLift.CrossLocus := by
  refine ⟨hv, Equiv.refl _, ?_⟩
  intro i j hi hj
  change ‖v i + v j‖ = 1
  fin_cases i <;> fin_cases j
  · exact False.elim ((show ¬ (2 ≤ (0 : Fin 5).val) from by decide) hj)
  · exact False.elim ((show ¬ (2 ≤ (1 : Fin 5).val) from by decide) hj)
  · exact c02
  · exact c03
  · exact c04
  · exact False.elim ((show ¬ (2 ≤ (0 : Fin 5).val) from by decide) hj)
  · exact False.elim ((show ¬ (2 ≤ (1 : Fin 5).val) from by decide) hj)
  · exact c12
  · exact c13
  · exact c14
  · exact False.elim ((show ¬ ((2 : Fin 5).val < 2) from by decide) hi)
  · exact False.elim ((show ¬ ((2 : Fin 5).val < 2) from by decide) hi)
  · exact False.elim ((show ¬ ((2 : Fin 5).val < 2) from by decide) hi)
  · exact False.elim ((show ¬ ((2 : Fin 5).val < 2) from by decide) hi)
  · exact False.elim ((show ¬ ((2 : Fin 5).val < 2) from by decide) hi)
  · exact False.elim ((show ¬ ((3 : Fin 5).val < 2) from by decide) hi)
  · exact False.elim ((show ¬ ((3 : Fin 5).val < 2) from by decide) hi)
  · exact False.elim ((show ¬ ((3 : Fin 5).val < 2) from by decide) hi)
  · exact False.elim ((show ¬ ((3 : Fin 5).val < 2) from by decide) hi)
  · exact False.elim ((show ¬ ((3 : Fin 5).val < 2) from by decide) hi)
  · exact False.elim ((show ¬ ((4 : Fin 5).val < 2) from by decide) hi)
  · exact False.elim ((show ¬ ((4 : Fin 5).val < 2) from by decide) hi)
  · exact False.elim ((show ¬ ((4 : Fin 5).val < 2) from by decide) hi)
  · exact False.elim ((show ¬ ((4 : Fin 5).val < 2) from by decide) hi)
  · exact False.elim ((show ¬ ((4 : Fin 5).val < 2) from by decide) hi)

set_option maxHeartbeats 12000000

/-- Actual converse of Lemma 5 in the paper's scalar domain. -/
theorem realize_feasible (a b c p ρ : ℝ) (hf : feasible a b c p ρ) :
    ∃ v : Tuple E3, v∈C53GraphLift.CrossLocus ∧
      lengthSum v=radial p (a+b+c) ρ := by
  rcases hf with ⟨ha,hab,hbc,hp,hp1,hprod,hs,hρ,hbound⟩
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have ha2 : 0<a^2 := sq_pos_of_pos ha
  have hb2 : 0<b^2 := sq_pos_of_pos hb
  have hc2 : 0<c^2 := sq_pos_of_pos hc
  have hD : 1<denom a c p := C53CrossAlgebra.denominator_gt_one a b c p ha.le hab hbc hp1 hs
  have hρ2 : ρ^2≤1 := by
    have hh := mul_le_mul_of_nonneg_left hD.le (sq_nonneg ρ)
    simpa using hh.trans hbound
  have hfull := C53OrderedCurve.full_denominator a b c p ha hab hbc hp hp1 hprod hs
  have hmirror : 4*(1-p)≤denom a c p := by
    change max (max 1 (4*(1-p))) (denom a c p)=denom a c p at hfull
    have hh : 4*(1-p)≤max (max 1 (4*(1-p))) (denom a c p) :=
      (le_max_right 1 (4*(1-p))).trans (le_max_left _ _)
    simpa only [hfull] using hh
  have hcD : c^2≤denom a c p := le_max_left _ _
  have hpD : 4-2*p-a^2≤denom a c p := le_max_right _ _
  have hab2 : a^2≤b^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0≤a+b by positivity)]
  have hbc2 : b^2≤c^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hbc) (show 0≤b+c by positivity)]
  have hR : 0≤1-ρ^2 := by linarith
  let m := (c^2-2)/2
  let n := (b^2-2)/2
  let k := (a^2-2)/2
  have hm : 0<1-m^2 := by
    have hh := mul_pos hc2 (show 0<4-c^2 by linarith)
    dsimp [m]; nlinarith only [hh]
  have hdet : 1+2*m*n*k-m^2-n^2-k^2=0 := by
    have hpoly := gram_determinant (c^2) (b^2) (a^2)
    have hprod2 := congrArg (fun t : ℝ => t^2) hprod
    have hsum2 := congrArg (fun t : ℝ => (t-4)^2) hs
    have he : (c^2)*(b^2)*(a^2)=(c^2+b^2+a^2-4)^2 := by
      have hsum : c^2+b^2+a^2-4 = -p := by linarith only [hs]
      rw [hsum]
      nlinarith only [hprod2]
    dsimp [m,n,k]
    rw [he,sub_self] at hpoly
    nlinarith only [hpoly]
  obtain ⟨X,Y,Z,hX2,hY2,hZ2,hX,hY,hZ,hXY,hXZ,hYZ⟩ := planar_gram_realization m n k hm hdet
  let x : V3 := ρ • X
  let y : V3 := ρ • Y
  let z : V3 := ρ • Z
  let d : V3 := ![0,0,Real.sqrt (1-ρ^2)]
  have scale_dot (u v : V3) : dot (ρ • u) (ρ • v)=ρ^2*dot u v := by
    simp only [dot,Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.smul_apply,smul_eq_mul,add_zero]
    ring
  have scale_sq (u : V3) : C53GraphGeometry.sq (ρ • u)=ρ^2*C53GraphGeometry.sq u := scale_dot u u
  have hx : C53GraphGeometry.sq x=ρ^2 := by
    change C53GraphGeometry.sq (ρ • X)=ρ^2
    rw [scale_sq,hX,mul_one]
  have hy : C53GraphGeometry.sq y=ρ^2 := by
    change C53GraphGeometry.sq (ρ • Y)=ρ^2
    rw [scale_sq,hY,mul_one]
  have hz : C53GraphGeometry.sq z=ρ^2 := by
    change C53GraphGeometry.sq (ρ • Z)=ρ^2
    rw [scale_sq,hZ,mul_one]
  have hxy : dot x y=ρ^2*(c^2-2)/2 := by
    change dot (ρ • X) (ρ • Y)=ρ^2*(c^2-2)/2
    rw [scale_dot,hXY]
    change ρ^2*((c^2-2)/2)=ρ^2*(c^2-2)/2
    ring
  have hxz : dot x z=ρ^2*(b^2-2)/2 := by
    change dot (ρ • X) (ρ • Z)=ρ^2*(b^2-2)/2
    rw [scale_dot,hXZ]
    change ρ^2*((b^2-2)/2)=ρ^2*(b^2-2)/2
    ring
  have hyz : dot y z=ρ^2*(a^2-2)/2 := by
    change dot (ρ • Y) (ρ • Z)=ρ^2*(a^2-2)/2
    rw [scale_dot,hYZ]
    change ρ^2*((a^2-2)/2)=ρ^2*(a^2-2)/2
    ring
  have hd : C53GraphGeometry.sq d=1-ρ^2 := by
    simp [d,C53GraphGeometry.sq,dot,Fin.sum_univ_succ,Fin.sum_univ_zero,← pow_two,Real.sq_sqrt hR]
  have hdx : dot x d=0 := by simp [x,d,dot,Fin.sum_univ_succ,Fin.sum_univ_zero,hX2]
  have hdy : dot y d=0 := by simp [y,d,dot,Fin.sum_univ_succ,Fin.sum_univ_zero,hY2]
  have hdz : dot z d=0 := by simp [z,d,dot,Fin.sum_univ_succ,Fin.sum_univ_zero,hZ2]
  let v : Tuple E3 := fun i => WithLp.toLp 2 (rawTuple x y z d i)
  have ht := frame_table x y z d a b c p ρ hs hx hy hz hxy hxz hyz hd hdx hdy hdz
  dsimp only at ht
  obtain ⟨h0,h1,h2,h3,h4,h01,h02,h03,h04,h12,h13,h14,h23,h24,h34⟩ := ht
  have single (i : Fin 5) : ‖v i‖^2=C53GraphGeometry.sq (rawTuple x y z d i) := norm_sq_raw _
  have pair (i j : Fin 5) : ‖v i+v j‖^2=C53GraphGeometry.sq (rawTuple x y z d i+rawTuple x y z d j) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [v,C53GraphGeometry.sq,dot,pow_two]
  have hbnd (t : ℝ) (ht : t≤denom a c p) : ρ^2*t≤1 :=
    (mul_le_mul_of_nonneg_left ht (sq_nonneg ρ)).trans hbound
  have hbase0 : ρ^2*a^2≤1 := hbnd _ (hab2.trans (hbc2.trans hcD))
  have hbase1 : ρ^2*b^2≤1 := hbnd _ (hbc2.trans hcD)
  have hbase2 : ρ^2*c^2≤1 := hbnd _ hcD
  have hpair0 : 4*ρ^2*(1-p)≤1 := by nlinarith only [hbnd _ hmirror]
  have hpair1 : ρ^2*(4-2*p-c^2)≤1 := hbnd _ (by linarith only [hab2,hbc2,hpD])
  have hpair2 : ρ^2*(4-2*p-b^2)≤1 := hbnd _ (by linarith only [hab2,hpD])
  have hpair3 : ρ^2*(4-2*p-a^2)≤1 := hbnd _ hpD
  have h0le : 1-p*ρ^2≤1 := by nlinarith only [mul_nonneg hp.le (sq_nonneg ρ)]
  have b0 : ‖v 0‖≤1 := norm_bound _ (by rw [single,h0] <;> exact h0le)
  have b1 : ‖v 1‖≤1 := norm_bound _ (by rw [single,h1] <;> exact h0le)
  have b2 : ‖v 2‖≤1 := norm_bound _ (by rw [single,h2] <;> exact hbase0)
  have b3 : ‖v 3‖≤1 := norm_bound _ (by rw [single,h3] <;> exact hbase1)
  have b4 : ‖v 4‖≤1 := norm_bound _ (by rw [single,h4] <;> exact hbase2)
  have b01 : ‖v 0+v 1‖≤1 := norm_bound _ (by rw [pair,h01] <;> exact hpair0)
  have b02 : ‖v 0+v 2‖≤1 := norm_bound _ (by rw [pair,h02] <;> exact le_rfl)
  have b03 : ‖v 0+v 3‖≤1 := norm_bound _ (by rw [pair,h03] <;> exact le_rfl)
  have b04 : ‖v 0+v 4‖≤1 := norm_bound _ (by rw [pair,h04] <;> exact le_rfl)
  have b12 : ‖v 1+v 2‖≤1 := norm_bound _ (by rw [pair,h12] <;> exact le_rfl)
  have b13 : ‖v 1+v 3‖≤1 := norm_bound _ (by rw [pair,h13] <;> exact le_rfl)
  have b14 : ‖v 1+v 4‖≤1 := norm_bound _ (by rw [pair,h14] <;> exact le_rfl)
  have b23 : ‖v 2+v 3‖≤1 := norm_bound _ (by rw [pair,h23] <;> exact hpair1)
  have b24 : ‖v 2+v 4‖≤1 := norm_bound _ (by rw [pair,h24] <;> exact hpair2)
  have b34 : ‖v 3+v 4‖≤1 := norm_bound _ (by rw [pair,h34] <;> exact hpair3)
  have htotal : total v = 0 := by
    ext i
    change (∑ j : Fin 5, v j) i=0
    simp [v,rawTuple,sum5_numerals] <;> ring
  have hv : v∈zeroBody :=
    zeroBody_of_table v htotal b0 b1 b2 b3 b4 b01 b02 b03 b04 b12 b13 b14 b23 b24 b34
  have hpρ : 0≤1-p*ρ^2 := by
    have hh := mul_le_mul_of_nonneg_right hp1.le (sq_nonneg ρ)
    linarith only [hh,hρ2]
  have hv0 : ‖v 0‖=Real.sqrt (1-p*ρ^2) := norm_of_sq _ _ (Real.sqrt_nonneg _) (by rw [single,h0,Real.sq_sqrt hpρ])
  have hv1 : ‖v 1‖=Real.sqrt (1-p*ρ^2) := norm_of_sq _ _ (Real.sqrt_nonneg _) (by rw [single,h1,Real.sq_sqrt hpρ])
  have hv2 : ‖v 2‖=ρ*a := norm_of_sq _ _ (by positivity) (by rw [single,h2]; ring)
  have hv3 : ‖v 3‖=ρ*b := norm_of_sq _ _ (by positivity) (by rw [single,h3]; ring)
  have hv4 : ‖v 4‖=ρ*c := norm_of_sq _ _ (by positivity) (by rw [single,h4]; ring)
  have c02 : ‖v 0+v 2‖=1 := norm_of_sq _ 1 (by norm_num) (by rw [pair,h02] <;> norm_num)
  have c03 : ‖v 0+v 3‖=1 := norm_of_sq _ 1 (by norm_num) (by rw [pair,h03] <;> norm_num)
  have c04 : ‖v 0+v 4‖=1 := norm_of_sq _ 1 (by norm_num) (by rw [pair,h04] <;> norm_num)
  have c12 : ‖v 1+v 2‖=1 := norm_of_sq _ 1 (by norm_num) (by rw [pair,h12] <;> norm_num)
  have c13 : ‖v 1+v 3‖=1 := norm_of_sq _ 1 (by norm_num) (by rw [pair,h13] <;> norm_num)
  have c14 : ‖v 1+v 4‖=1 := norm_of_sq _ 1 (by norm_num) (by rw [pair,h14] <;> norm_num)
  refine ⟨v, crossLocus_of_table v hv c02 c03 c04 c12 c13 c14, ?_⟩
  simp only [lengthSum,sum5_numerals,hv0,hv1,hv2,hv3,hv4,radial]
  ring

#print axioms realize_feasible
end C53CrossRealization
