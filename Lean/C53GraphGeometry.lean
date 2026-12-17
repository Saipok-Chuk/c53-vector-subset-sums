import Mathlib.Algebra.BigOperators.Fin
import C53Arithmetic
import C53Tangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Further local certificates for Lemmas 13–17. Coordinate geometry is
expressed over R³ using the Euclidean sum of squares, not the sup norm of
ordinary functions. The five full local-maximality exclusions are not
proved here: construction and feasibility of the perturbation curves and
identification of their derivatives are still needed. -/
open scoped BigOperators
noncomputable section
namespace C53GraphGeometry

abbrev V3 := Fin 3 → ℝ

def dot (v w : V3) : ℝ := ∑ i, v i*w i

def sq (v : V3) : ℝ := dot v v

/-- The four-cross-pair frame used in both triangle cases, directly from
all four equations in the three-dimensional coordinate model. -/
theorem four_cross_frame (W D E : V3)
    (h1 : sq (W+D+E)=1) (h2 : sq (W+D-E)=1)
    (h3 : sq (W-D+E)=1) (h4 : sq (W-D-E)=1) :
    dot W D=0 ∧ dot W E=0 ∧ dot D E=0 ∧ sq W+sq D+sq E=1 := by
  simp only [sq,dot,Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.add_apply,Pi.sub_apply] at h1 h2 h3 h4 ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [h1,h2,h3,h4]

/-- The converse: fixing the frame preserves all four cross pairs. -/
theorem four_cross_frame_converse (W D E : V3)
    (h1 : dot W D=0) (h2 : dot W E=0) (h3 : dot D E=0)
    (h4 : sq W+sq D+sq E=1) :
    sq (W+D+E)=1 ∧ sq (W+D-E)=1 ∧ sq (W-D+E)=1 ∧ sq (W-D-E)=1 := by
  simp only [sq,dot,Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.add_apply,Pi.sub_apply] at h1 h2 h3 h4 ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [h1,h2,h3,h4]

/-- Two equal unit equations give the orthogonal circle used in the path
and bull exclusions. c is the fixed central vector. -/
theorem circle_frame (y c : V3) (h1 : sq (y+(1/2:ℝ) • c)=1)
    (h2 : sq (y-(1/2:ℝ) • c)=1) :
    dot y c=0 ∧ sq y=1-sq c/4 := by
  simp only [sq,dot,Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul] at h1 h2 ⊢
  constructor <;> nlinarith only [h1,h2]

/-- Exact reduction of the second derivative of a moving length. The
hypotheses are the squared length, projection, and differentiated
length identities; this proves the displayed formula in P5 and bull. -/
theorem circle_curvature (p p1 p2 R2 B2 s j2 t v : ℝ)
    (hp : 0<p) (ht : 0<t) (hB : B2=R2-v/2) (hL : p^2=R2+B2-2*s)
    (hj : j2=R2*(B2-v^2/(4*t))-s^2)
    (h1 : p^2*p1^2=j2) (h2 : p*p2+p1^2=s)
    (hR : R2=1-t/4) : 4*p^3*p2=v^2/t-p^4 := by
  have hm := congrArg (fun x : ℝ => 4*p^2*x) h2
  have hl := congrArg (fun x : ℝ => x^2) hL
  have hb := congrArg (fun x : ℝ => x^2) hB
  have hr := congrArg (fun x : ℝ => x*(v^2/t)) hR
  have hJ : 4*j2=4*R2*B2-R2*(v^2/t)-4*s^2 := by rw [hj]; ring
  have hrv : (R2+t/4)*(v^2/t)=v^2/t := by rw [hR]; ring
  have hv : t*(v^2/t)=v^2 := by field_simp [ne_of_gt ht]
  have hdiff : (R2-B2)^2=v^2/4 := by rw [hB]; ring
  have hprod := congrArg (fun x : ℝ => 4*s*x) hL
  nlinarith only [hm,hl,h1,hJ,hrv,hv,hdiff,hprod]

/-- Tail graph: nonnegative pair multipliers yield the strict signs of
u and v, with the no-three-equal restrictions made explicit. -/
theorem tail_kernel_signs (p u v : ℝ)
    (hp1 : p≤1) (h1 : 0≤p*(1-u)) (h2 : u≤p)
    (h3 : 0≤(u-1)*v) (h4 : p≤u*v)
    (hnot1 : ¬ (p=1 ∧ u=1)) (hnot0u : ¬ (p=0 ∧ u=0))
    (hnot0v : ¬ (p=0 ∧ v=0)) : 0≤p ∧ u<0 ∧ v<0 := by
  have hp : 0≤p := by
    by_contra! hn
    have hneg : p*(1-u)<0 := mul_neg_of_neg_of_pos hn (by linarith)
    linarith
  have hu1 : u<1 := by
    by_contra! hn
    exact hnot1 ⟨by linarith,by linarith⟩
  have hv : v≤0 := by
    by_contra! hn
    have hneg := mul_neg_of_neg_of_pos (show u-1<0 by linarith) hn
    linarith
  have hvs : v<0 := by
    by_contra! hn
    have hv0 : v=0 := le_antisymm hv hn
    have hp0 : p=0 := by rw [hv0,mul_zero] at h4; linarith
    exact hnot0v ⟨hp0,hv0⟩
  have hus : u<0 := by
    by_contra! hn
    have hnon := mul_nonpos_of_nonneg_of_nonpos hn hv
    have hp0 : p=0 := by linarith
    have hu0 : u=0 := by linarith
    exact hnot0u ⟨hp0,hu0⟩
  exact ⟨hp,hus,hvs⟩

/-- The affine stress trace for the tail graph, before adding the
nonnegative squared-projection terms. -/
theorem tail_trace (p s t θ : ℝ) (hp : 0≤p) (hs : 0<s) (ht : 0<t) (hθ : 0<θ) :
    0 < θ*((p+s)*(p+t)+(1+s)*(1+t)+(1+s)*(p+s)+t*(1+p+s+t))-2*θ*(s*t-p) := by
  have h := C53Closure.tail_trace_positive p s t hp hs ht
  have he : (p+s)*(p+t)+(1+s)*(1+t)+(1+s)*(p+s)+t*(1+p+s+t)-2*(s*t-p) =
    (1+p+s+t)^2-s*t+p := by ring
  calc
    0 < θ*((1+p+s+t)^2-s*t+p) := mul_pos hθ h
    _ = _ := by rw [← he]; ring

/-- The symmetric bull branch is impossible, from the exact stress and
circle equations; unlike the asymmetric branch this uses no estimates. -/
theorem bull_symmetric_impossible (h r g : ℝ) (hg : 1/2<g)
    (hh : h=2*g*r) (hc : 1-h^2/4=g^2*(4*r^2-1)) (hunit : h^2≤1) : False := by
  have hsq := congrArg (fun x : ℝ => x^2) hh
  have hpos := mul_pos (sub_pos.mpr hg) (show 0<g+1/2 by linarith)
  nlinarith only [hsq,hc,hunit,hpos]

/-- The key concavity-endpoint polynomial in the fork proof. -/
theorem fork_endpoint_certificate (e : ℝ) :
    let D0 := 9*(1-e^2)+e
    2*(3-e)*(1-e)*D0+3*(1-e)^2-(1-e)*(1+3*e)*D0^2 =
      -(1-e)^2*(24+36*e+264*e*(1-e)+270*e^2*(1-e)+243*e^2*(1-e^2)) := by
  dsimp; ring

theorem fork_endpoint_negative (e : ℝ) (he : 0<e) (he1 : e<1) :
    let D0 := 9*(1-e^2)+e
    2*(3-e)*(1-e)*D0+3*(1-e)^2-(1-e)*(1+3*e)*D0^2 < 0 := by
  dsimp
  have hcert := fork_endpoint_certificate e
  dsimp at hcert
  rw [hcert]
  have h1 : 0<1-e := by linarith
  have h2 : 0<1-e^2 := by nlinarith only [mul_pos h1 (show 0<1+e by linarith)]
  have h3 : 0<24+36*e+264*e*(1-e)+270*e^2*(1-e)+243*e^2*(1-e^2) := by positivity
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos h1 2)) h3

/-- In the two-leaf graph, the comparison with the chord bound is strict
on the entire interval, including both endpoints. -/
theorem leaves_strict_comparison (k t : ℝ) (hk : 0<k) (hk1 : k<1)
    (ht : 0≤t) (htk : t≤k) : ((1-k*t)/(1-t))^2<4+3*k-5*k^2+4*k*t := by
  have hc := C53Closure.two_leaves_chord_bound k t hk1 ht htk
  have h0 : 0<3+3*k-5*k^2 := by
    nlinarith only [mul_pos hk (sub_pos.mpr hk1),hk1]
  have h1 : 0<3+3*k-5*k^2+(3*k-2)*k := by
    have h := mul_pos (show 0<1+k by linarith) (show 0<3-2*k by linarith)
    nlinarith only [h]
  have hpos : 0<3+3*k-5*k^2+(3*k-2)*t := by
    by_cases hs : 0≤3*k-2
    · linarith only [h0,mul_nonneg hs ht]
    · have h := mul_nonneg (show 0≤2-3*k by linarith) (sub_nonneg.mpr htk)
      nlinarith only [h,h1]
  linarith only [hc,hpos]

#print axioms four_cross_frame
#print axioms circle_frame
#print axioms circle_curvature
#print axioms tail_kernel_signs
#print axioms tail_trace
#print axioms bull_symmetric_impossible
#print axioms fork_endpoint_negative
#print axioms leaves_strict_comparison
end C53GraphGeometry
