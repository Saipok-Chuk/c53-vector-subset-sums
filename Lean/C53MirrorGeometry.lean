import C53GraphGeometry
import C53CrossAlgebra
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-! Actual coordinate geometry of the mirror family in Lemma 5.
The forward frame and a planar unit triple with the prescribed pair
squares are proved, rather than postulated as scalar representation data.
The full converse including all bounds and orbit classification is separate. -/
open scoped BigOperators
noncomputable section
namespace C53MirrorGeometry
open C53GraphGeometry

/-- Normalize the three coordinate indices before polynomial tactics. -/
private theorem dot_coordinates (u v : V3) :
    dot u v = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change u 0*v 0 + (u 1*v 1 + (u 2*v 2 + 0)) = _
  ring

/-- Subtract the two mirror equations. -/
theorem mirror_pair (d x : V3) (h1 : C53GraphGeometry.sq (x+d)=1) (h2 : C53GraphGeometry.sq (x-d)=1) :
    dot d x=0 ∧ C53GraphGeometry.sq x+C53GraphGeometry.sq d=1 := by
  simp only [C53GraphGeometry.sq,dot_coordinates,Pi.add_apply,Pi.sub_apply] at h1 h2 ⊢
  constructor <;> nlinarith only [h1,h2]

/-- The six cross-pair constraints force three equal-radius vectors in
the plane perpendicular to the difference of the two mirror vectors. -/
theorem six_cross_frame (v0 v1 v2 v3 v4 : V3)
    (hz : v0+v1+v2+v3+v4=0)
    (h02 : C53GraphGeometry.sq (v0+v2)=1) (h12 : C53GraphGeometry.sq (v1+v2)=1)
    (h03 : C53GraphGeometry.sq (v0+v3)=1) (h13 : C53GraphGeometry.sq (v1+v3)=1)
    (h04 : C53GraphGeometry.sq (v0+v4)=1) (h14 : C53GraphGeometry.sq (v1+v4)=1) :
    ∃ w d x y z : V3,
      v0=w+d ∧ v1=w-d ∧ v2=x-w ∧ v3=y-w ∧ v4=z-w ∧ x+y+z=w ∧
      dot d x=0 ∧ dot d y=0 ∧ dot d z=0 ∧ dot d w=0 ∧
      C53GraphGeometry.sq x+C53GraphGeometry.sq d=1 ∧ C53GraphGeometry.sq y=C53GraphGeometry.sq x ∧ C53GraphGeometry.sq z=C53GraphGeometry.sq x := by
  let w : V3 := (1/2:ℝ) • (v0+v1)
  let d : V3 := (1/2:ℝ) • (v0-v1)
  let x := w+v2
  let y := w+v3
  let z := w+v4
  have e0 : v0=w+d := by funext i; simp [w,d,Pi.smul_apply,smul_eq_mul]; ring
  have e1 : v1=w-d := by funext i; simp [w,d,Pi.smul_apply,smul_eq_mul]; ring
  have e2 : v2=x-w := by dsimp [x]; abel
  have e3 : v3=y-w := by dsimp [y]; abel
  have e4 : v4=z-w := by dsimp [z]; abel
  have he : x+y+z=w := by
    funext i
    have h := congrFun hz i
    simp only [Pi.add_apply,Pi.zero_apply] at h
    simp [x,y,z,w,Pi.smul_apply,smul_eq_mul]
    linarith only [h]
  have hx1 : x+d=v0+v2 := by rw [e0]; dsimp [x]; abel
  have hx2 : x-d=v1+v2 := by rw [e1]; dsimp [x]; abel
  have hy1 : y+d=v0+v3 := by rw [e0]; dsimp [y]; abel
  have hy2 : y-d=v1+v3 := by rw [e1]; dsimp [y]; abel
  have hz1 : z+d=v0+v4 := by rw [e0]; dsimp [z]; abel
  have hz2 : z-d=v1+v4 := by rw [e1]; dsimp [z]; abel
  obtain ⟨hx,hxx⟩ := mirror_pair d x (by rw [hx1]; exact h02) (by rw [hx2]; exact h12)
  obtain ⟨hy,hyy⟩ := mirror_pair d y (by rw [hy1]; exact h03) (by rw [hy2]; exact h13)
  obtain ⟨hhz,hzz⟩ := mirror_pair d z (by rw [hz1]; exact h04) (by rw [hz2]; exact h14)
  have hw : dot d w=0 := by
    rw [← he]
    simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    exact (by unfold dot at hx hy hhz; linarith only [hx,hy,hhz])
  exact ⟨w,d,x,y,z,e0,e1,e2,e3,e4,he,hx,hy,hhz,hw,hxx,by linarith,by linarith⟩

/-- Explicit determinant of the three columns. -/
def tripleDet (x y z : V3) : ℝ :=
  x 0*(y 1*z 2-y 2*z 1)-x 1*(y 0*z 2-y 2*z 0)+x 2*(y 0*z 1-y 1*z 0)

/-- A nonzero normal to three columns forces determinant zero. This is
proved by the cofactor identities, with no rank assertion assumed. -/
theorem planar_det_zero (d x y z : V3) (hd : d≠0)
    (hx : dot d x=0) (hy : dot d y=0) (hz : dot d z=0) : tripleDet x y z=0 := by
  simp only [dot_coordinates] at hx hy hz
  have e0 : d 0*tripleDet x y z=0 := by
    unfold tripleDet
    linear_combination (y 1*z 2-y 2*z 1)*hx+(x 2*z 1-x 1*z 2)*hy+(x 1*y 2-x 2*y 1)*hz
  have e1 : d 1*tripleDet x y z=0 := by
    unfold tripleDet
    linear_combination (y 2*z 0-y 0*z 2)*hx+(x 0*z 2-x 2*z 0)*hy+(x 2*y 0-x 0*y 2)*hz
  have e2 : d 2*tripleDet x y z=0 := by
    unfold tripleDet
    linear_combination (y 0*z 1-y 1*z 0)*hx+(x 1*z 0-x 0*z 1)*hy+(x 0*y 1-x 1*y 0)*hz
  by_contra h
  apply hd
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp e0).resolve_right h
  · exact (mul_eq_zero.mp e1).resolve_right h
  · exact (mul_eq_zero.mp e2).resolve_right h

/-- Explicit planar Gram determinant identity for arbitrary columns. -/
theorem triple_gram (x y z : V3) :
    C53GraphGeometry.sq x*C53GraphGeometry.sq y*C53GraphGeometry.sq z+2*dot x y*dot x z*dot y z-
      C53GraphGeometry.sq x*(dot y z)^2-C53GraphGeometry.sq y*(dot x z)^2-C53GraphGeometry.sq z*(dot x y)^2=(tripleDet x y z)^2 := by
  simp only [C53GraphGeometry.sq,dot_coordinates,tripleDet]
  ring

/-- For normalized planar unit vectors, the geometric determinant is
exactly the scalar constraint of Lemma 5. -/
theorem planar_scalar_relation (d x y z : V3) (a b c : ℝ)
    (hd : d≠0) (hx : dot d x=0) (hy : dot d y=0) (hz : dot d z=0)
    (hxx : C53GraphGeometry.sq x=1) (hyy : C53GraphGeometry.sq y=1) (hzz : C53GraphGeometry.sq z=1)
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hA : C53GraphGeometry.sq (y+z)=a^2) (hB : C53GraphGeometry.sq (x+z)=b^2) (hC : C53GraphGeometry.sq (x+y)=c^2)
    (hs : C53GraphGeometry.sq (x+y+z)≤1) : a^2+b^2+c^2+a*b*c=4 := by
  have hxy : dot x y=(c^2-2)/2 := by
    simp only [C53GraphGeometry.sq,dot_coordinates,Pi.add_apply] at hxx hyy hC ⊢
    nlinarith only [hxx,hyy,hC]
  have hxz : dot x z=(b^2-2)/2 := by
    simp only [C53GraphGeometry.sq,dot_coordinates,Pi.add_apply] at hxx hzz hB ⊢
    nlinarith only [hxx,hzz,hB]
  have hyz : dot y z=(a^2-2)/2 := by
    simp only [C53GraphGeometry.sq,dot_coordinates,Pi.add_apply] at hyy hzz hA ⊢
    nlinarith only [hyy,hzz,hA]
  have hsum : a^2+b^2+c^2≤4 := by
    simp only [C53GraphGeometry.sq,dot_coordinates,Pi.add_apply] at hxx hyy hzz hA hB hC hs
    nlinarith only [hxx,hyy,hzz,hA,hB,hC,hs]
  have hg := triple_gram x y z
  rw [planar_det_zero d x y z hd hx hy hz,hxx,hyy,hzz,hxy,hxz,hyz] at hg
  have hpoly := C53CrossAlgebra.gram_determinant (a^2) (b^2) (c^2)
  have he : a^2*b^2*c^2=(a^2+b^2+c^2-4)^2 := by nlinarith only [hg,hpoly]
  exact C53CrossAlgebra.gram_relation a b c ha hb hc hsum he

/-- Explicit 2-dimensional unit columns realizing any prescribed
positive scalar triple. d,e,f are their pair inner products. -/
theorem planar_gram_realization (d e f : ℝ) (hd : 0<1-d^2)
    (hdet : 1+2*d*e*f-d^2-e^2-f^2=0) :
    ∃ x y z : V3, x 2=0 ∧ y 2=0 ∧ z 2=0 ∧
      C53GraphGeometry.sq x=1 ∧ C53GraphGeometry.sq y=1 ∧ C53GraphGeometry.sq z=1 ∧ dot x y=d ∧ dot x z=e ∧ dot y z=f := by
  let s := Real.sqrt (1-d^2)
  have hs : 0<s := Real.sqrt_pos.2 hd
  have hs2 : s^2=1-d^2 := Real.sq_sqrt hd.le
  have ht : e^2+((f-d*e)/s)^2=1 := by
    have he : (e^2+((f-d*e)/s)^2-1)*s^2=0 := by
      calc
        _ = (e^2-1)*s^2+(f-d*e)^2 := by field_simp [hs.ne']; ring
        _ = 0 := by rw [hs2]; nlinarith only [hdet]
    have hh := (mul_eq_zero.mp he).resolve_right (pow_ne_zero 2 hs.ne')
    linarith only [hh]
  refine ⟨![1,0,0],![d,s,0],![e,(f-d*e)/s,0],?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals (norm_num [C53GraphGeometry.sq,dot_coordinates] <;>
    first | exact ht | (linarith only [hs2,ht]) | ring | (field_simp [hs.ne'] <;> ring))
  all_goals
    have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    calc
      d*e - d*e*s*s⁻¹ + s*f*s⁻¹ = d*e - d*e*(s*s⁻¹) + f*(s*s⁻¹) := by ring
      _ = f := by rw [hss]; ring

#print axioms six_cross_frame
#print axioms planar_scalar_relation
#print axioms planar_gram_realization
end C53MirrorGeometry
