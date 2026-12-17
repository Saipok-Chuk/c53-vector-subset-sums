import C53MirrorGeometry
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! Explicit feasible-equality curves for Lemmas 13, 15, 16, 17.
A rational circle parametrization avoids trigonometric APIs. The strict
inequalities are preserved locally by continuity; the full objective
curvature and singleton-layer analysis still have to be linked. -/
open scoped BigOperators Topology
open Filter Set
noncomputable section
namespace C53GraphArcs
open C53GraphGeometry

def rc (t : ℝ) : ℝ := (1-t^2)/(1+t^2)
def rs (t : ℝ) : ℝ := (2*t)/(1+t^2)
def rot (u b : V3) (t : ℝ) : V3 := rc t • u+rs t • b

theorem unit_coefficients (t : ℝ) : (rc t)^2+(rs t)^2=1 := by
  have h : 1+t^2≠0 := by positivity
  unfold rc rs
  field_simp [h] <;> ring

@[simp] theorem rot_zero (u b : V3) : rot u b 0=u := by
  norm_num [rot,rc,rs]

theorem continuous_rot (u b : V3) : Continuous (rot u b) := by
  have hden : ∀ t : ℝ, 1+t^2 ≠ 0 := fun t => ne_of_gt (by positivity)
  have hd : Continuous (fun t : ℝ => 1+t^2) := by fun_prop
  have hc : Continuous rc := by
    unfold rc
    exact (show Continuous (fun t : ℝ => 1-t^2) by fun_prop).div hd hden
  have hs : Continuous rs := by
    unfold rs
    exact (show Continuous (fun t : ℝ => 2*t) by fun_prop).div hd hden
  unfold rot
  exact (hc.smul continuous_const).add (hs.smul continuous_const)

theorem rot_sq (u b : V3) (h : C53GraphGeometry.sq u=C53GraphGeometry.sq b) (horth : dot u b=0) (t : ℝ) :
    C53GraphGeometry.sq (rot u b t)=C53GraphGeometry.sq u := by
  have he : C53GraphGeometry.sq (rot u b t)=(rc t)^2*C53GraphGeometry.sq u+(rs t)^2*C53GraphGeometry.sq b+2*rc t*rs t*dot u b := by
    simp only [C53GraphGeometry.sq,dot,rot,Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,← h,horth]
  have hh := congrArg (fun x : ℝ => x*C53GraphGeometry.sq u) (unit_coefficients t)
  nlinarith only [hh]

theorem rot_perp (u b c : V3) (hu : dot u c=0) (hb : dot b c=0) (t : ℝ) :
    dot (rot u b t) c=0 := by
  have he : dot (rot u b t) c=rc t*dot u c+rs t*dot b c := by
    simp only [dot,rot,Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp [he,hu,hb]

/-- The two varying active pair bounds in the path and bull remain
exactly one throughout the rotation. -/
theorem circle_pair_preservation (y b c : V3) (h : C53GraphGeometry.sq y=C53GraphGeometry.sq b)
    (horth : dot y b=0) (hy : dot y c=0) (hb : dot b c=0)
    (hR : C53GraphGeometry.sq y+C53GraphGeometry.sq c/4=1) (t : ℝ) :
    C53GraphGeometry.sq (rot y b t+(1/2:ℝ) • c)=1 ∧ C53GraphGeometry.sq (rot y b t-(1/2:ℝ) • c)=1 := by
  have hsq := rot_sq y b h horth t
  have hc := rot_perp y b c hy hb t
  simp only [C53GraphGeometry.sq,dot,Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul] at hsq hc hR ⊢
  constructor <;> nlinarith only [hsq,hc,hR]

/-- The actual five-vector path frame. The bull frame is obtained by
relabelling the first, third and fourth coordinates. -/
def pathTuple (A B c y : V3) : Fin 5 → V3 :=
  ![A-(1/2:ℝ) • c, y-B, c, -y-A, B-(1/2:ℝ) • c]

theorem path_zero (A B c y : V3) : (∑ i, pathTuple A B c y i)=0 := by
  simp [pathTuple,Fin.sum_univ_succ] <;> (funext k; simp [Pi.smul_apply,smul_eq_mul] <;> ring)

theorem path_active_equalities (A B c y y' : V3)
    (hplus : C53GraphGeometry.sq (y'+(1/2:ℝ) • c)=1) (hminus : C53GraphGeometry.sq (y'-(1/2:ℝ) • c)=1) :
    let v := pathTuple A B c y
    let w := pathTuple A B c y'
    C53GraphGeometry.sq (w 0+w 3)=1 ∧ C53GraphGeometry.sq (w 1+w 4)=1 ∧
    w 0+w 2=v 0+v 2 ∧ w 0+w 4=v 0+v 4 ∧
    w 2+w 4=v 2+v 4 ∧ w 1+w 3=v 1+v 3 ∧ w 2=v 2 := by
  dsimp [pathTuple]
  have h03 : A-(1/2:ℝ) • c+(-y'-A)=-(y'+(1/2:ℝ) • c) := by abel
  have h14 : y'-B+(B-(1/2:ℝ) • c)=y'-(1/2:ℝ) • c := by abel
  have hneg (x : V3) : C53GraphGeometry.sq (-x)=C53GraphGeometry.sq x := by
    simp only [C53GraphGeometry.sq,dot,Pi.neg_apply,neg_mul_neg]
  refine ⟨?_,?_,rfl,rfl,rfl,?_,rfl⟩
  · rw [h03,hneg,hplus]
  · rw [h14,hminus]
  · abel

/-- Tail: moving B on the sphere centered at E+2W keeps pair 04
exactly active. The four other cross-pair sums do not depend on B. -/
def triangleTuple (W D E B : V3) : Fin 5 → V3 :=
  ![-(2:ℝ) • W, W-B+D, W-B-D, B+E, B-E]

theorem tail_sphere (W D E U b : V3) (hu : C53GraphGeometry.sq U=1) (hb : C53GraphGeometry.sq b=1)
    (horth : dot U b=0) (t : ℝ) :
    let B := E+(2:ℝ) • W+rot U b t
    let v := triangleTuple W D E B
    C53GraphGeometry.sq (v 0+v 4)=1 ∧
      v 1+v 3=W+D+E ∧ v 1+v 4=W+D-E ∧
      v 2+v 3=W-D+E ∧ v 2+v 4=W-D-E := by
  have he := rot_sq U b (hu.trans hb.symm) horth t
  dsimp [triangleTuple]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hcancel : -(2:ℝ) • W+(E+(2:ℝ) • W+rot U b t-E)=rot U b t := by
      simp only [neg_smul]
      abel
    rw [hcancel,he,hu]
  all_goals abel

/-- Triangle with two leaves: replacing d² by d²+δ and e² by e²−δ
preserves their sum and gives actual nonnegative radii. -/
theorem leaves_radii (d e δ : ℝ) (hd : 0≤d) (he : 0<e)
    (hδ : 0<δ) (hδe : δ≤e^2) :
    let D := Real.sqrt (d^2+δ)
    let E := Real.sqrt (e^2-δ)
    D^2+E^2=d^2+e^2 ∧ d<D ∧ E<e := by
  dsimp
  have hD := Real.sq_sqrt (show 0≤d^2+δ by positivity)
  have hE := Real.sq_sqrt (sub_nonneg.mpr hδe)
  refine ⟨by linarith only [hD,hE],?_,?_⟩
  · by_contra! hn
    have hh := mul_nonneg (sub_nonneg.mpr hn) (add_nonneg hd (Real.sqrt_nonneg (d^2+δ)))
    nlinarith only [hh,hD,hδ]
  · by_contra! hn
    have hh := mul_nonneg (sub_nonneg.mpr hn) (add_nonneg he.le (Real.sqrt_nonneg (e^2-δ)))
    nlinarith only [hh,hE,hδ]

/-- Strict decrease of the two varying singleton/pair squared norms,
provided the smaller radius is still larger than |b|. -/
theorem leaves_decrease (e E b C : ℝ) (h : E<e) (hpos : |b|<E) :
    C+E^2+2*E*b<C+e^2+2*e*b ∧ C+E^2-2*E*b<C+e^2-2*e*b := by
  have hb := le_abs_self b
  have hnb := neg_le_abs b
  constructor
  · have hh := mul_pos (sub_pos.mpr h) (show 0<e+E+2*b by linarith)
    nlinarith only [hh]
  · have hh := mul_pos (sub_pos.mpr h) (show 0<e+E-2*b by linarith)
    nlinarith only [hh]

/-- Any fixed finite list of strict constraints persists locally; the
exact active equalities must be supplied by the curve construction. -/
theorem strict_constraint_persists (f : ℝ → ℝ) (hf : ContinuousAt f 0) (h : f 0<1) :
    ∀ᶠ t in 𝓝 (0:ℝ), f t<1 :=
  hf.tendsto.eventually (Iio_mem_nhds h)

#print axioms circle_pair_preservation
#print axioms path_active_equalities
#print axioms tail_sphere
#print axioms leaves_radii
#print axioms leaves_decrease
end C53GraphArcs
