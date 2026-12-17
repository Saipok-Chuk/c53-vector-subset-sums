import C53Alternatives
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Second-order necessary conditions for a finite sum of Euclidean norms
under finitely many squared-norm constraints, over an arbitrary real vector
space of variations. In C53 this space is the zero-sum subspace. The proof
uses actual quadratic arcs and an exact continuous norm remainder, rather
than assuming the existence of second derivatives or feasible perturbations.
This file is a proof-script candidate until compiled in the pinned toolchain. -/
open scoped BigOperators Topology
open Filter Set
noncomputable section
namespace C53SecondOrder

variable {X V : Type*} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def arc {E : Type*} [AddCommGroup E] [Module ℝ E] (v z y : E) (t : ℝ) : E :=
  v+t • z+(t^2/2) • y

@[simp] theorem arc_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (v z y : E) :
    arc v z y 0=v := by simp [arc]

theorem map_arc (A : X →ₗ[ℝ] V) (x z y : X) (t : ℝ) :
    A (arc x z y t)=arc (A x) (A z) (A y) t := by simp [arc]

def qrem (v z y : V) (t : ℝ) : ℝ :=
  ‖z‖^2+inner ℝ v y+t*inner ℝ z y+t^2/4*‖y‖^2

theorem norm_sq_arc (v z y : V) (t : ℝ) :
    ‖arc v z y t‖^2=‖v‖^2+2*t*inner ℝ v z+t^2*qrem v z y t := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [arc,qrem,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq]
  simp only [real_inner_comm z v,real_inner_comm y v,real_inner_comm y z]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

def normFirst (v z : V) : ℝ := inner ℝ v z/‖v‖

def normSecond (v z : V) : ℝ := ‖z‖^2/‖v‖-(inner ℝ v z)^2/‖v‖^3

def normRem (v z y : V) (t : ℝ) : ℝ :=
  let l := ‖v‖
  let n := ‖arc v z y t‖
  let b := 2*inner ℝ v z
  let q := qrem v z y t
  2*(q/(n+l)-b*(b+t*q)/(2*l*(n+l)^2))

/-- Elementary rationalization at a positive reference length. No limiting
argument or differential formula is assumed in this identity. -/
private theorem rationalization (n l b q t : ℝ) (hl : 0<l) (hn : 0≤n)
    (h : (n-l)*(n+l)=t*(b+t*q)) :
    n=l+t*b/(2*l)+t^2*(q/(n+l)-b*(b+t*q)/(2*l*(n+l)^2)) := by
  have hd : 0<n+l := by linarith
  have hdiff : n-l=t*(b+t*q)/(n+l) := (eq_div_iff (ne_of_gt hd)).2 h
  have he : t*b/(n+l)=t*b/(2*l)-t*b*(n-l)/(2*l*(n+l)) := by
    field_simp [ne_of_gt hl,ne_of_gt hd] <;> ring
  calc
    n=l+t*(b+t*q)/(n+l) := by linarith only [hdiff]
    _=l+t*b/(n+l)+t^2*q/(n+l) := by ring
    _=l+(t*b/(2*l)-t*b*(n-l)/(2*l*(n+l)))+t^2*q/(n+l) := by rw [he]
    _=l+t*b/(2*l)+t^2*(q/(n+l)-b*(b+t*q)/(2*l*(n+l)^2)) := by
      rw [hdiff]
      field_simp [ne_of_gt hl,ne_of_gt hd] <;> ring

theorem norm_expansion (v z y : V) (hv : 0<‖v‖) (t : ℝ) :
    ‖arc v z y t‖=‖v‖+t*normFirst v z+(t^2/2)*normRem v z y t := by
  have h := norm_sq_arc v z y t
  have hh : (‖arc v z y t‖-‖v‖)*(‖arc v z y t‖+‖v‖)=
      t*(2*inner ℝ v z+t*qrem v z y t) := by nlinarith only [h]
  have he := rationalization _ _ _ _ _ hv (norm_nonneg _) hh
  unfold normFirst normRem
  dsimp
  calc
    _ = ‖v‖+t*(2*inner ℝ v z)/(2*‖v‖)+t^2*(qrem v z y t/(‖arc v z y t‖+‖v‖)-
      (2*inner ℝ v z)*(2*inner ℝ v z+t*qrem v z y t)/(2*‖v‖*(‖arc v z y t‖+‖v‖)^2)) := he
    _ = _ := by
      field_simp [ne_of_gt hv,show ‖arc v z y t‖+‖v‖ ≠ 0 by positivity] <;> ring

theorem normRem_zero (v z y : V) (hv : 0<‖v‖) :
    normRem v z y 0=normFirst v y+normSecond v z := by
  simp only [normRem,arc_zero,qrem,normFirst,normSecond]
  field_simp [ne_of_gt hv] <;> ring

theorem normRem_continuous (v z y : V) (hv : 0<‖v‖) :
    ContinuousAt (normRem v z y) 0 := by
  have hq : ContinuousAt (qrem v z y) 0 := by
    unfold qrem
    fun_prop
  have hn : ContinuousAt (fun t : ℝ => ‖arc v z y t‖ + ‖v‖) 0 := by
    unfold arc
    fun_prop
  have hd : (fun t : ℝ => ‖arc v z y t‖ + ‖v‖) 0 ≠ 0 := by
    change ‖arc v z y 0‖ + ‖v‖ ≠ 0
    rw [arc_zero]
    positivity
  have hnum : ContinuousAt (fun t : ℝ => (2*inner ℝ v z)*(2*inner ℝ v z+t*qrem v z y t)) 0 := by
    unfold qrem
    fun_prop
  have hden : ContinuousAt (fun t : ℝ => 2*‖v‖*(‖arc v z y t‖+‖v‖)^2) 0 := by
    unfold arc
    fun_prop
  have hd' : (fun t : ℝ => 2*‖v‖*(‖arc v z y t‖+‖v‖)^2) 0 ≠ 0 := by
    change 2*‖v‖*(‖arc v z y 0‖+‖v‖)^2 ≠ 0
    rw [arc_zero]
    positivity
  exact ((hq.div hn hd).sub (hnum.div hden hd')).const_mul 2

/-- Each strict polynomial sign at t=0 persists for sufficiently small
positive t. The right-hand filter is nontrivial on the real line. -/
private theorem eventually_positive (f : ℝ→ℝ) (hc : ContinuousAt f 0) (h : 0<f 0) :
    ∀ᶠ t in 𝓝[Set.Ioi (0:ℝ)] 0, 0<f t :=
  hc.continuousWithinAt.tendsto.eventually (Ioi_mem_nhds h)

private theorem eventually_t_pos : ∀ᶠ t in 𝓝[Set.Ioi (0:ℝ)] 0, 0<t :=
  self_mem_nhdsWithin

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def objective (A : ι → X →ₗ[ℝ] V) (x : X) : ℝ := ∑ i, ‖A i x‖

def objFirst (A : ι → X →ₗ[ℝ] V) (x : X) : X →ₗ[ℝ] ℝ where
  toFun y := ∑ i, normFirst (A i x) (A i y)
  map_add' y z := by
    simp only [normFirst,map_add,inner_add_right,add_div,Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [normFirst,map_smul,real_inner_smul_right,smul_eq_mul,mul_div_assoc,Finset.mul_sum,RingHom.id_apply]

def objSecond (A : ι → X →ₗ[ℝ] V) (x z : X) : ℝ := ∑ i, normSecond (A i x) (A i z)

def objRem (A : ι → X →ₗ[ℝ] V) (x z y : X) (t : ℝ) : ℝ :=
  ∑ i, normRem (A i x) (A i z) (A i y) t

theorem obj_expansion (A : ι → X →ₗ[ℝ] V) (x z y : X)
    (hx : ∀ i, 0<‖A i x‖) (t : ℝ) :
    objective A (arc x z y t)=objective A x+t*objFirst A x z+(t^2/2)*objRem A x z y t := by
  unfold objective objRem
  change (∑ i, ‖A i (arc x z y t)‖)=(∑ i, ‖A i x‖)+
    t*(∑ i, normFirst (A i x) (A i z))+(t^2/2)*(∑ i, normRem (A i x) (A i z) (A i y) t)
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_arc,norm_expansion _ _ _ (hx i)]

theorem objRem_zero (A : ι → X →ₗ[ℝ] V) (x z y : X) (hx : ∀ i, 0<‖A i x‖) :
    objRem A x z y 0=objFirst A x y+objSecond A x z := by
  change (∑ i, normRem (A i x) (A i z) (A i y) 0)=
    (∑ i, normFirst (A i x) (A i y))+(∑ i, normSecond (A i x) (A i z))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => normRem_zero _ _ _ (hx i))

theorem objRem_continuous (A : ι → X →ₗ[ℝ] V) (x z y : X) (hx : ∀ i, 0<‖A i x‖) :
    ContinuousAt (objRem A x z y) 0 := by
  have h : ∀ i, ContinuousAt (normRem (A i x) (A i z) (A i y)) 0 :=
    fun i => normRem_continuous _ _ _ (hx i)
  unfold objRem
  fun_prop (disch := assumption)

def constraintFirst (B : κ → X →ₗ[ℝ] V) (x : X) (k : κ) : X →ₗ[ℝ] ℝ where
  toFun y := inner ℝ (B k x) (B k y)
  map_add' y z := by simp [map_add,inner_add_right]
  map_smul' c y := by simp [map_smul,real_inner_smul_right,smul_eq_mul]

def Critical (B : κ → X →ₗ[ℝ] V) (x z : X) :=
  {k : κ // ‖B k x‖^2=1 ∧ constraintFirst B x k z=0}

noncomputable instance (B : κ → X →ₗ[ℝ] V) (x z : X) : Fintype (Critical B x z) := by
  classical
  unfold Critical
  infer_instance

noncomputable instance [DecidableEq κ] (B : κ → X →ₗ[ℝ] V) (x z : X) :
    DecidableEq (Critical B x z) := by
  unfold Critical
  infer_instance

/-- Constraints whose value is strictly below one remain strict; active
constraints with negative first derivative or negative second coefficient
also become strict along the positive quadratic arc. -/
theorem constraint_eventual (B : κ → X →ₗ[ℝ] V) (x z y : X) (k : κ)
    (hf : ‖B k x‖^2≤1)
    (hfirst : ‖B k x‖^2=1 → constraintFirst B x k z≤0)
    (hsecond : ‖B k x‖^2=1 → constraintFirst B x k z=0 →
      ‖B k z‖^2+constraintFirst B x k y<0) :
    ∀ᶠ t in 𝓝[Set.Ioi (0:ℝ)] 0, ‖B k (arc x z y t)‖^2<1 := by
  let v := B k x
  let u := B k z
  let w := B k y
  have he : ∀ t : ℝ, ‖B k (arc x z y t)‖^2=‖v‖^2+2*t*inner ℝ v u+t^2*qrem v u w t := by
    intro t; rw [map_arc]; exact norm_sq_arc _ _ _ _
  by_cases ha : ‖B k x‖^2=1
  · have ha' : ‖v‖^2=1 := ha
    have h1 : inner ℝ v u≤0 := hfirst ha
    by_cases hz : inner ℝ v u=0
    · have hq : qrem v u w 0<0 := by
        simpa [qrem,v,u,w,constraintFirst] using hsecond ha hz
      have hc : ContinuousAt (fun t : ℝ => -qrem v u w t) 0 := by unfold qrem; fun_prop
      have hp := eventually_positive _ hc (by simpa using neg_pos.mpr hq)
      filter_upwards [hp,eventually_t_pos] with t ht htp
      rw [he,ha',hz]
      have hprod := mul_pos (sq_pos_of_pos htp) ht
      nlinarith only [hprod]
    · have hc : ContinuousAt (fun t : ℝ => -(2*inner ℝ v u+t*qrem v u w t)) 0 := by
        unfold qrem; fun_prop
      have hp := eventually_positive _ hc (by simp; linarith [lt_of_le_of_ne h1 hz])
      filter_upwards [hp,eventually_t_pos] with t ht htp
      rw [he,ha']
      have hprod := mul_pos htp ht
      nlinarith only [hprod]
  · have hlt : ‖v‖^2<1 := lt_of_le_of_ne hf ha
    have hc : ContinuousAt (fun t : ℝ => 1-(‖v‖^2+2*t*inner ℝ v u+t^2*qrem v u w t)) 0 := by
      unfold qrem; fun_prop
    have hp := eventually_positive _ hc (by simpa using sub_pos.mpr hlt)
    filter_upwards [hp] with t ht
    rw [he]
    linarith only [ht]

/-- Signed linear map for the affine alternative. `none` is the objective;
`some k` is a critical active constraint. -/
def signedMap (A : ι → X →ₗ[ℝ] V) (B : κ → X →ₗ[ℝ] V) (x z : X) :
    X →ₗ[ℝ] (Option (Critical B x z) → ℝ) where
  toFun y i := match i with
    | none => objFirst A x y
    | some k => -constraintFirst B x k.val y
  map_add' y w := by
    funext i; cases i <;> simp [map_add] <;> ring
  map_smul' c y := by
    funext i; cases i <;> simp [map_smul,smul_eq_mul] <;> ring

def signedConstant (A : ι → X →ₗ[ℝ] V) (B : κ → X →ₗ[ℝ] V) (x z : X) :
    Option (Critical B x z) → ℝ
  | none => objSecond A x z
  | some k => -‖B k.val z‖^2

/-- Second-order multiplier theorem for the exact class of objectives and
constraints in C53. It derives both stationarity and the curvature inequality
from actual global maximality. The zero-sum restriction is imposed by taking
X to be the zero-sum submodule, not by weakening this theorem. -/
theorem second_order_multipliers (A : ι → X →ₗ[ℝ] V) (B : κ → X →ₗ[ℝ] V) (x z : X)
    (hx : ∀ i, 0<‖A i x‖) (hf : ∀ k, ‖B k x‖^2≤1)
    (hmax : ∀ y : X, (∀ k, ‖B k y‖^2≤1) → objective A y≤objective A x)
    (hz : objFirst A x z=0)
    (hcrit : ∀ k, ‖B k x‖^2=1 → constraintFirst B x k z≤0) :
    ∃ w : Critical B x z → ℝ, (∀ k, 0≤w k) ∧
      (∀ y : X, objFirst A x y=∑ k : Critical B x z, w k*constraintFirst B x k.val y) ∧
      objSecond A x z≤∑ k : Critical B x z, w k*‖B k.val z‖^2 := by
  classical
  let L := signedMap A B x z
  let b := signedConstant A B x z
  have hdir : ∀ i : Option (Critical B x z), i≠none → 0<L (-x) i := by
    intro i hi
    cases i with
    | none => exact (hi rfl).elim
    | some k =>
      change 0 < -inner ℝ (B k.val x) (B k.val (-x))
      rw [map_neg,inner_neg_right,neg_neg,real_inner_self_eq_norm_sq,k.property.1]
      norm_num
  have hinfeasible : ¬ ∃ y : X, ∀ i : Option (Critical B x z), 0<b i+L y i := by
    rintro ⟨y,hy⟩
    have ho : 0<objRem A x z y 0 := by
      rw [objRem_zero _ _ _ _ hx]
      have hh := hy none
      change 0<objSecond A x z+objFirst A x y at hh
      linarith only [hh]
    have hc : ∀ k, ‖B k x‖^2=1 → constraintFirst B x k z=0 →
        ‖B k z‖^2+constraintFirst B x k y<0 := by
      intro k hk hz'
      have hh := hy (some (⟨k,hk,hz'⟩ : Critical B x z))
      change 0< -‖B k z‖^2-constraintFirst B x k y at hh
      linarith only [hh]
    have he : ∀ᶠ t in 𝓝[Set.Ioi (0:ℝ)] 0, ∀ k, ‖B k (arc x z y t)‖^2<1 := by
      apply Filter.eventually_all.2
      intro k
      exact constraint_eventual B x z y k (hf k) (hcrit k) (hc k)
    have hp := eventually_positive _ (objRem_continuous A x z y hx) ho
    have hex : ∀ᶠ t in 𝓝[Set.Ioi (0:ℝ)] 0, objective A x<objective A (arc x z y t) := by
      filter_upwards [hp,eventually_t_pos] with t ht htp
      rw [obj_expansion _ _ _ _ hx,hz,mul_zero,add_zero]
      have hh := mul_pos (sq_pos_of_pos htp) ht
      linarith only [hh]
    obtain ⟨t,ht,hfeas⟩ := (hex.and he).exists
    exact (not_lt_of_ge (hmax _ (fun k => (hfeas k).le))) ht
  obtain ⟨w,hw0,hw,hstation,hcurv⟩ := C53Alternatives.normalized_alternative L b none (-x) hdir hinfeasible
  refine ⟨fun k => w (some k),fun k => hw (some k),?_,?_⟩
  · intro y
    have h := hstation y
    rw [Fintype.sum_option] at h
    change w none*objFirst A x y+(∑ k : Critical B x z, w (some k)*(-constraintFirst B x k.val y))=0 at h
    rw [hw0,one_mul] at h
    simp only [mul_neg,Finset.sum_neg_distrib] at h
    linarith only [h]
  · rw [Fintype.sum_option] at hcurv
    change w none*objSecond A x z+(∑ k : Critical B x z, w (some k)*(-‖B k.val z‖^2))≤0 at hcurv
    rw [hw0,one_mul] at hcurv
    simp only [mul_neg,Finset.sum_neg_distrib] at hcurv
    linarith only [hcurv]

/-- First-order KKT is the special case z=0, retaining every active constraint. -/
theorem first_order_multipliers (A : ι → X →ₗ[ℝ] V) (B : κ → X →ₗ[ℝ] V) (x : X)
    (hx : ∀ i, 0<‖A i x‖) (hf : ∀ k, ‖B k x‖^2≤1)
    (hmax : ∀ y : X, (∀ k, ‖B k y‖^2≤1) → objective A y≤objective A x) :
    ∃ w : Critical B x 0 → ℝ, (∀ k, 0≤w k) ∧
      ∀ y : X, objFirst A x y=∑ k : Critical B x 0, w k*constraintFirst B x k.val y := by
  obtain ⟨w,hw,hs,_⟩ := second_order_multipliers A B x 0 hx hf hmax (by simp) (by intro k _; simp)
  exact ⟨w,hw,hs⟩

#print axioms norm_sq_arc
#print axioms norm_expansion
#print axioms second_order_multipliers
#print axioms first_order_multipliers
end C53SecondOrder
