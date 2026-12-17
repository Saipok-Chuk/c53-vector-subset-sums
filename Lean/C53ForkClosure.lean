import C53GraphGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Close the final fork inequality via a concavity argument at an
explicit rational comparison point, avoiding construction of the positive
root w+. The hypotheses of the last theorem are the scalar quantities
from the fork geometry (not the conclusion of the graph exclusion). -/
noncomputable section
namespace C53ForkClosure

def G (e w : ℝ) : ℝ := ((1-e)*(1+3*e)-2*(3-e)*w-3*w^2)/4
def B (e : ℝ) : ℝ := 1+2*e
def Cg (e : ℝ) : ℝ := 6*(1+e)^2+2/3*(1-e)
def D0 (e : ℝ) : ℝ := 9*(1-e^2)+e
def Cw (e : ℝ) : ℝ := (2*B e/3)*D0 e
def D (e w : ℝ) : ℝ := Cg e*G e w+Cw e*w-2/3*(1-e)*B e

theorem G_comparison (e : ℝ) (he : 0<e) (he1 : e<1) :
    0<D0 e ∧ 0<G e ((1-e)/D0 e) := by
  have h1 : 0<1-e^2 := by nlinarith only [mul_pos (sub_pos.mpr he1) (show 0<1+e by linarith)]
  have hd : 0<D0 e := by unfold D0; positivity
  refine ⟨hd,?_⟩
  have h := C53GraphGeometry.fork_endpoint_negative e he he1
  dsimp at h
  have heq : 4*(D0 e)^2*G e ((1-e)/D0 e) =
      (1-e)*(1+3*e)*(D0 e)^2-2*(3-e)*(1-e)*D0 e-3*(1-e)^2 := by
    unfold G
    field_simp [hd.ne'] <;> ring
  have hpos : 0<4*(D0 e)^2*G e ((1-e)/D0 e) := by
    rw [heq]
    unfold D0
    linarith only [h]
  exact pos_of_mul_pos_right hpos (by positivity)

/-- On the entire feasible interval G≥0 the endpoint polynomial D is
strictly positive. The proof splits at (1-e)/D0 rather than w+. -/
theorem fork_D_pos (e w : ℝ) (he : 0<e) (he1 : e<1) (hw : 0≤w) (hG : 0≤G e w) : 0<D e w := by
  obtain ⟨hd,hG0⟩ := G_comparison e he he1
  let w0 := (1-e)/D0 e
  have hw0 : 0<w0 := div_pos (sub_pos.mpr he1) hd
  have hg : 0<Cg e := by unfold Cg; positivity
  have hb : 0<B e := by unfold B; positivity
  have hc : 0<Cw e := by unfold Cw; positivity
  have hcancel : Cw e*w0=2/3*(1-e)*B e := by
    unfold Cw w0
    field_simp [hd.ne'] <;> ring
  have hD0 : 0<D e 0 := by
    have heq : D e 0=(1-e)*(1+e)^2*(2+9*e)/2 := by unfold D Cg G Cw B D0; ring
    rw [heq]
    positivity
  have hDw0 : 0<D e w0 := by
    unfold D
    rw [hcancel]
    linarith only [mul_pos hg hG0]
  by_cases h : w0<w
  · unfold D
    have h1 := mul_pos hc (sub_pos.mpr h)
    have h2 := mul_nonneg hg.le hG
    linarith only [hcancel,h1,h2]
  · have hle : w≤w0 := le_of_not_gt h
    have heq : w0*D e w-(w0-w)*D e 0-w*D e w0 = 3/4*Cg e*w0*w*(w0-w) := by
      unfold D G
      ring
    have hn : 0≤3/4*Cg e*w0*w*(w0-w) := by positivity
    by_cases hwz : w=0
    · simpa [hwz] using hD0
    · have hwpos : 0<w := lt_of_le_of_ne hw (Ne.symm hwz)
      have h1 := mul_nonneg (sub_nonneg.mpr hle) hD0.le
      have h2 := mul_pos hwpos hDw0
      have h3 : 0<w0*D e w := by linarith only [heq,hn,h1,h2]
      exact pos_of_mul_pos_right h3 hw0.le

/-- Final contradiction, using the exact D identity and the previously
certified inequality from the two leaf singleton bounds. -/
theorem fork_final (e w u x k2 J Z Q : ℝ)
    (he : 0<e) (he1 : e<1) (hw : 0≤w) (hG : 0≤G e w)
    (hJ : 0<J) (hx : 0<x) (hu : 3/5<1-u) (hx' : x<3/20)
    (hD : D e w=6*(1+e)*Q-2*Z)
    (hxZ : 2*J*B e*x=Z) (hkQ : 4*J*B e*k2=(1+e)*Q)
    (hbound : 4*(1-u)*k2≤x^2) : False := by
  have hpos := fork_D_pos e w he he1 hw hG
  have hb : 0<B e := by unfold B; positivity
  have hm : 0<4*J*B e := by positivity
  have heq : D e w=4*J*B e*(6*k2-x) := by
    nlinarith only [hD,hxZ,hkQ]
  rw [heq] at hpos
  have hk : x/6<k2 := by
    have hh := pos_of_mul_pos_right hpos hm.le
    linarith
  exact C53Closure.fork_scalar_contradiction u x k2 hx hu hx' hk hbound

#print axioms fork_D_pos
#print axioms fork_final
end C53ForkClosure
