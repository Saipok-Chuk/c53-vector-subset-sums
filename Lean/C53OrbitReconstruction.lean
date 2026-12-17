import C53Normalize
import C53MirrorGeometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination

/-! Candidate reconstruction of paper Lemma 2. Unlike a coordinate-chart proof,
this proves Gram equality before extending an isometry. Both endpoints included. -/
open scoped BigOperators
noncomputable section
namespace C53OrbitReconstruction
open C53Reduction C53Existence C53Target C53Normalize C53FeasibleFamily
abbrev V := Tuple E3
abbrev I := Fin 5

def gram (v : V) (i j : I) : ℝ := inner ℝ (v i) (v j)

def fixedY (v : V) : Prop := v ∈ zeroBody ∧ ‖v 3‖^2=1 ∧
    ‖v 0+v 2‖^2=1 ∧ ‖v 0+v 3‖^2=1 ∧ ‖v 0+v 4‖^2=1 ∧
    ‖v 1+v 2‖^2=1 ∧ ‖v 1+v 3‖^2=1 ∧ ‖v 1+v 4‖^2=1 ∧ ‖v 3+v 4‖^2=1

def model (r b : ℝ) : I → I → ℝ :=
  ![![r,(b-1)/2,(1-r-b)/2,-r/2,0],
    ![(b-1)/2,r,(1-r-b)/2,-r/2,0],
    ![(1-r-b)/2,(1-r-b)/2,b,(r-1)/2,(r-1)/2],
    ![-r/2,-r/2,(r-1)/2,1,(r-1)/2],
    ![0,0,(r-1)/2,(r-1)/2,1-r]]

private theorem gram_symm (v : V) (i j : I) : gram v i j=gram v j i := real_inner_comm _ _
private theorem gram_diag (v : V) (i : I) : gram v i i=‖v i‖^2 := real_inner_self_eq_norm_sq _
private theorem gram_pair (v : V) (i j : I) :
    ‖v i+v j‖^2=gram v i i+gram v j j+2*gram v i j := by
  rw [norm_add_sq_real]
  simp only [gram,real_inner_self_eq_norm_sq]
  <;> ring
private theorem gram_row (v : V) (hz : total v=0) (i : I) :
    gram v i 0+gram v i 1+gram v i 2+gram v i 3+gram v i 4=0 := by
  have h : (∑ j : I, gram v i j)=0 := by
    unfold gram
    rw [← inner_sum,show (∑ j : I,v j)=0 from hz,inner_zero_right]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
  change gram v i 0+(gram v i 1+(gram v i 2+(gram v i 3+gram v i 4)))=0 at h
  linarith only [h]

/-- Row sums and active constraints determine all entries up to two scalars. -/
theorem gram_two_parameters (v : V) (h : fixedY v) :
    gram v=model (gram v 0 0) (gram v 2 2) := by
  rcases h with ⟨hv,h3,h02,h03,h04,h12,h13,h14,h34⟩
  rw [← gram_diag] at h3
  rw [gram_pair] at h02 h03 h04 h12 h13 h14 h34
  have hr0 := gram_row v hv.1 0
  have hr1 := gram_row v hv.1 1
  have hr2 := gram_row v hv.1 2
  have hr3 := gram_row v hv.1 3
  have hr4 := gram_row v hv.1 4
  have hs10 := gram_symm v 1 0
  have hs20 := gram_symm v 2 0
  have hs30 := gram_symm v 3 0
  have hs40 := gram_symm v 4 0
  have hs21 := gram_symm v 2 1
  have hs31 := gram_symm v 3 1
  have hs41 := gram_symm v 4 1
  have hs32 := gram_symm v 3 2
  have hs42 := gram_symm v 4 2
  have hs43 := gram_symm v 4 3
  funext i j
  fin_cases i <;> fin_cases j <;> simp [model] <;> linarith only [h3,h02,h03,h04,h12,h13,h14,h34,hr0,hr1,hr2,hr3,hr4,hs10,hs20,hs30,hs40,hs21,hs31,hs41,hs32,hs42,hs43]

private def coord (x : E3) : C53GraphGeometry.V3 := fun i => x i
private theorem coord_dot (x y : E3) : C53GraphGeometry.dot (coord x) (coord y)=inner ℝ x y := by
  simp [coord,C53GraphGeometry.dot,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
private theorem coord_sq (x : E3) : C53GraphGeometry.sq (coord x)=‖x‖^2 := by
  rw [C53GraphGeometry.sq,coord_dot,real_inner_self_eq_norm_sq]
private theorem coord_ne (x : E3) (h : x≠0) : coord x≠0 := by
  intro hn
  apply h
  ext i
  exact congrFun hn i

/-- The rank-three condition fixes the remaining scalar, including the
coincident mirror case and r=1. No nondegeneracy hypothesis is added. -/
theorem gram_one_parameter (v : V) (h : fixedY v) :
    ∃ r : ℝ, 0≤r ∧ r≤1 ∧ gram v=model r (C53Scalar.f r) := by
  let r := gram v 0 0
  let b := gram v 2 2
  have hG : gram v=model r b := gram_two_parameters v h
  have hr0 : 0≤r := by dsimp [r]; rw [gram_diag]; positivity
  have hr1 : r≤1 := by
    dsimp [r]; rw [gram_diag]
    have hh := h.1.2.1 0
    nlinarith [norm_nonneg (v 0),mul_nonneg (sub_nonneg.mpr hh) (show 0≤1+‖v 0‖ by positivity)]
  have hb0 : 0≤b := by dsimp [b]; rw [gram_diag]; positivity
  have hb1 : b≤1 := by
    dsimp [b]; rw [gram_diag]
    have hh := h.1.2.1 2
    nlinarith [norm_nonneg (v 2),mul_nonneg (sub_nonneg.mpr hh) (show 0≤1+‖v 2‖ by positivity)]
  have hentry (i j : I) : inner ℝ (v i) (v j)=model r b i j := congrFun (congrFun hG i) j
  have h01 := hentry 0 1
  have h10 := hentry 1 0
  have h00 := hentry 0 0
  have h11 := hentry 1 1
  have h02 := hentry 0 2
  have h12 := hentry 1 2
  have h03 := hentry 0 3
  have h13 := hentry 1 3
  have h22 := hentry 2 2
  have h33 := hentry 3 3
  have h23 := hentry 2 3
  simp [model] at h01 h10 h02 h12 h03 h13 h23
  change inner ℝ (v 0) (v 0) = r at h00
  change inner ℝ (v 1) (v 1) = r at h11
  change inner ℝ (v 2) (v 2) = b at h22
  change inner ℝ (v 3) (v 3) = 1 at h33
  let S := v 0+v 1
  let D := v 0-v 1
  have hS : ‖S‖^2=2*r+b-1 := by
    dsimp [S]
    rw [norm_add_sq_real]
    have h00sq := h00
    have h11sq := h11
    rw [real_inner_self_eq_norm_sq] at h00sq h11sq
    linarith only [h00sq,h11sq,h01]
  have hSle : ‖S‖^2≤1 := by
    have hh := h.1.2.2 0 1 (by decide)
    change ‖S‖≤1 at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤1+‖S‖ by positivity)]
  have hb : b=C53Scalar.f r := by
    by_cases he : r=1
    · have hb' : b=0 := by linarith only [hS,hSle,hb0,he]
      rw [he,hb']; norm_num [C53Scalar.f]
    by_cases hd : D=0
    · have hv : v 0=v 1 := sub_eq_zero.mp hd
      have hh : inner ℝ (v 0) (v 0)=inner ℝ (v 0) (v 1) := by rw [hv]
      have hr : r=0 := by linarith only [hh,h00,h01,hb1,hr0]
      have hb' : b=1 := by linarith only [hh,h00,h01,hr]
      rw [hr,hb']; norm_num [C53Scalar.f]
    · have dS : C53GraphGeometry.dot (coord D) (coord S)=0 := by
        rw [coord_dot]; dsimp [D,S]
        rw [inner_sub_left,inner_add_right,inner_add_right]
        linarith only [h00,h01,h10,h11]
      have d2 : C53GraphGeometry.dot (coord D) (coord (v 2))=0 := by
        rw [coord_dot]; dsimp [D]; rw [inner_sub_left]; linarith only [h02,h12]
      have d3 : C53GraphGeometry.dot (coord D) (coord (v 3))=0 := by
        rw [coord_dot]; dsimp [D]; rw [inner_sub_left]; linarith only [h03,h13]
      have hdet := C53MirrorGeometry.planar_det_zero (coord D) (coord S) (coord (v 2)) (coord (v 3)) (coord_ne D hd) dS d2 d3
      have hh := C53MirrorGeometry.triple_gram (coord S) (coord (v 2)) (coord (v 3))
      rw [hdet] at hh
      simp only [coord_sq,coord_dot,zero_pow (by decide : (2:ℕ)≠0)] at hh
      have hS2 : inner ℝ S (v 2)=1-r-b := by dsimp [S]; rw [inner_add_left]; linarith only [h02,h12]
      have hS3 : inner ℝ S (v 3) = -r := by dsimp [S]; rw [inner_add_left]; linarith only [h03,h13]
      have h22sq := h22
      have h33sq := h33
      rw [real_inner_self_eq_norm_sq] at h22sq h33sq
      rw [hS,h22sq,h33sq,hS2,hS3,h23] at hh
      have hfactor : (r-1)*((1-r)*(3-2*r)-(3+r)*b)=0 := by nlinarith only [hh]
      have hz := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr he)
      unfold C53Scalar.f
      apply (eq_div_iff (show 3+r≠0 by linarith)).2
      nlinarith only [hz]
  exact ⟨r,hr0,hr1,by rw [← hb]; exact hG⟩

/-- Every explicit U satisfies the exact labeled Y equations. -/
theorem U_fixedY (r : ℝ) (hr : 0≤r) (hr1 : r≤1) : fixedY (U r) := by
  rw [← family_eq_U r hr hr1]
  have hd : (4*(3+r):ℝ)≠0 := by linarith
  obtain ⟨h0,h1,h2,h3,h4,h01,h02,h03,h04,h12,h13,h14,h23,h24,h34⟩ := C53.squared_norm_table r
  refine ⟨family_feasible r hr hr1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change ‖embed r (C53.u3 r)‖^2=1
    rw [norm_sq_embed r _ hr hr1,h3,div_self hd]
  · change ‖embed r (C53.u0 r) + embed r (C53.u2 r)‖^2=1
    rw [← embed_plus,norm_sq_embed r _ hr hr1,h02,div_self hd]
  · change ‖embed r (C53.u0 r) + embed r (C53.u3 r)‖^2=1
    rw [← embed_plus,norm_sq_embed r _ hr hr1,h03,div_self hd]
  · change ‖embed r (C53.u0 r) + embed r (C53.u4 r)‖^2=1
    rw [← embed_plus,norm_sq_embed r _ hr hr1,h04,div_self hd]
  · change ‖embed r (C53.u1 r) + embed r (C53.u2 r)‖^2=1
    rw [← embed_plus,norm_sq_embed r _ hr hr1,h12,div_self hd]
  · change ‖embed r (C53.u1 r) + embed r (C53.u3 r)‖^2=1
    rw [← embed_plus,norm_sq_embed r _ hr hr1,h13,div_self hd]
  · change ‖embed r (C53.u1 r) + embed r (C53.u4 r)‖^2=1
    rw [← embed_plus,norm_sq_embed r _ hr hr1,h14,div_self hd]
  · change ‖embed r (C53.u3 r) + embed r (C53.u4 r)‖^2=1
    rw [← embed_plus,norm_sq_embed r _ hr hr1,h34,div_self hd]

private theorem U_gram (r : ℝ) (hr : 0≤r) (hr1 : r≤1) : gram (U r)=model r (C53Scalar.f r) := by
  obtain ⟨s,hs,hs1,hg⟩ := gram_one_parameter (U r) (U_fixedY r hr hr1)
  have h0 : gram (U r) 0 0=r := by
    rw [gram_diag,← family_eq_U r hr hr1]
    change ‖embed r (C53.u0 r)‖^2=r
    rw [norm_sq_embed r _ hr hr1,(C53.squared_norm_table r).1]
    field_simp [show 3+r≠0 by linarith] <;> ring
  have hsr := congrFun (congrFun hg 0) 0
  simp [model,h0] at hsr
  simpa only [← hsr] using hg

private def lin (v : V) : (I → ℝ) →ₗ[ℝ] E3 where
  toFun c := ∑ i, c i • v i
  map_add' a b := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a b := by simp [Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]

private theorem lin_norm (u v : V) (hg : gram u=gram v) (c : I → ℝ) : ‖lin u c‖=‖lin v c‖ := by
  have hh (w : V) : ‖lin w c‖^2=∑ i : I, ∑ j : I, c i*c j*gram w i j := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (∑ i,c i • w i) (∑ j,c j • w j)=_
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_left,real_inner_smul_right]
    unfold gram
    ring
  have hsq : ‖lin u c‖^2=‖lin v c‖^2 := by rw [hh,hh,hg]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq

/-- Equal Gram matrices give a common orthogonal map even if the span
has dimension less than three. Extend the induced isometry on the range. -/
theorem gram_orbit (u v : V) (hg : gram u=gram v) :
    ∃ Q : E3 ≃ₗᵢ[ℝ] E3, ∀ i, v i=Q (u i) := by
  classical
  let S := LinearMap.range (lin u)
  have hpre (x : S) : ∃ a : I → ℝ, lin u a=x.val := x.property
  let pre (x : S) := Classical.choose (hpre x)
  have hp (x : S) : lin u (pre x)=x.val := Classical.choose_spec (hpre x)
  have hrespect (a b : I → ℝ) (h : lin u a=lin u b) : lin v a=lin v b := by
    have hz : lin u (a-b)=0 := by rw [map_sub,h,sub_self]
    have hh := lin_norm u v hg (a-b)
    rw [hz,norm_zero] at hh
    exact sub_eq_zero.mp (by rw [← map_sub]; exact norm_eq_zero.mp hh.symm)
  let L : S →ₗ[ℝ] E3 :=
    { toFun := fun x => lin v (pre x)
      map_add' := fun x y => by
        change lin v (pre (x+y))=lin v (pre x)+lin v (pre y)
        rw [← map_add]
        apply hrespect
        rw [hp,map_add,hp,hp] <;> rfl
      map_smul' := fun a x => by
        change lin v (pre (a • x))=a • lin v (pre x)
        rw [← map_smul]
        apply hrespect
        rw [hp,map_smul,hp] <;> rfl }
  let J : S →ₗᵢ[ℝ] E3 := ⟨L,fun x => by
    change ‖lin v (pre x)‖=‖x‖
    rw [← lin_norm u v hg,hp]; rfl⟩
  let K := J.extend
  have hsur : Function.Surjective K := (LinearMap.injective_iff_surjective (f := K.toLinearMap)).mp K.injective
  let Q := LinearIsometryEquiv.ofSurjective K hsur
  refine ⟨Q,?_⟩
  intro i
  let a : I → ℝ := fun j => if j=i then 1 else 0
  have ha (w : V) : lin w a=w i := by
    change (∑ j : I, a j • w j)=w i
    rw [Finset.sum_eq_single i]
    · simp [a]
    · intro j _ hji; simp [a,hji]
    · simp
  let x : S := ⟨u i,⟨a,ha u⟩⟩
  change v i=K x.val
  rw [show K x.val=J x from J.extend_apply x]
  change v i=lin v (pre x)
  rw [← ha v]
  apply hrespect
  rw [ha,hp] <;> rfl

/-- Paper Lemma 2 for the fixed labeling. -/
theorem reconstruct_fixed (v : V) (hv : fixedY v) :
    ∃ r : ℝ, 0≤r ∧ r≤1 ∧ ∃ Q : E3 ≃ₗᵢ[ℝ] E3, ∀ i, v i=Q (U r i) := by
  obtain ⟨r,hr,hr1,hg⟩ := gram_one_parameter v hv
  have he : gram (U r)=gram v := (U_gram r hr hr1).trans hg.symm
  obtain ⟨Q,hQ⟩ := gram_orbit (U r) v he
  exact ⟨r,hr,hr1,Q,hQ⟩

def Y (v : V) : Prop := ∃ π : Equiv.Perm I, fixedY (fun i => v (π i))

/-- Paper Lemma 2 with its permutation quantifier. -/
theorem reconstruct_Y (v : V) (hv : Y v) :
    ∃ r : ℝ, 0≤r ∧ r≤1 ∧ ∃ Q : E3 ≃ₗᵢ[ℝ] E3, ∃ π : Equiv.Perm I,
      ∀ i, v i=Q (U r (π i)) := by
  obtain ⟨π,hπ⟩ := hv
  obtain ⟨r,hr,hr1,Q,hQ⟩ := reconstruct_fixed _ hπ
  refine ⟨r,hr,hr1,Q,π.symm,?_⟩
  intro i
  simpa using hQ (π.symm i)

#print axioms reconstruct_Y
end C53OrbitReconstruction
