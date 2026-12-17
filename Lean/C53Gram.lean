import C53Slack
import Mathlib.Tactic.Ring

/-! Explicit five-vertex Gram quadratic certificate (Lemma 9).
The variables xᵢ are the squared singleton lengths and dᵢⱼ are the
pair slacks. No positive-semidefinite or rank claim is installed as an axiom.
Linking the nonzero kernel vector to rank three is still a separate step. -/
noncomputable section
namespace C53Gram

def quadratic (x0 x1 x2 x3 x4 d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 l0 l1 l2 l3 l4 : ℝ) : ℝ :=
    x0*l0^2 +
    x1*l1^2 +
    x2*l2^2 +
    x3*l3^2 +
    x4*l4^2 +
    (1-d01-x0-x1)*l0*l1 +
    (1-d02-x0-x2)*l0*l2 +
    (1-d03-x0-x3)*l0*l3 +
    (1-d04-x0-x4)*l0*l4 +
    (1-d12-x1-x2)*l1*l2 +
    (1-d13-x1-x3)*l1*l3 +
    (1-d14-x1-x4)*l1*l4 +
    (1-d23-x2-x3)*l2*l3 +
    (1-d24-x2-x4)*l2*l4 +
    (1-d34-x3-x4)*l3*l4

def triangleEnergy (d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 l0 l1 l2 l3 l4 : ℝ) : ℝ :=
    d01/2*((l2-l3)^2+(l2-l4)^2+(l3-l4)^2) +
    d02/2*((l1-l3)^2+(l1-l4)^2+(l3-l4)^2) +
    d03/2*((l1-l2)^2+(l1-l4)^2+(l2-l4)^2) +
    d04/2*((l1-l2)^2+(l1-l3)^2+(l2-l3)^2) +
    d12/2*((l0-l3)^2+(l0-l4)^2+(l3-l4)^2) +
    d13/2*((l0-l2)^2+(l0-l4)^2+(l2-l4)^2) +
    d14/2*((l0-l2)^2+(l0-l3)^2+(l2-l3)^2) +
    d23/2*((l0-l1)^2+(l0-l4)^2+(l1-l4)^2) +
    d24/2*((l0-l1)^2+(l0-l3)^2+(l1-l3)^2) +
    d34/2*((l0-l1)^2+(l0-l2)^2+(l1-l2)^2)

/-- The Gram decomposition evaluated on an arbitrary real five-vector. -/
theorem quadratic_decomposition (x0 x1 x2 x3 x4 d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 l0 l1 l2 l3 l4 : ℝ)
    (T : ℝ) (hT : T = d01 + d02 + d03 + d04 + d12 + d13 + d14 + d23 + d24 + d34)
    (h0 : x0 = (2+T)/3-(d01 + d02 + d03 + d04))
    (h1 : x1 = (2+T)/3-(d01 + d12 + d13 + d14))
    (h2 : x2 = (2+T)/3-(d02 + d12 + d23 + d24))
    (h3 : x3 = (2+T)/3-(d03 + d13 + d23 + d34))
    (h4 : x4 = (2+T)/3-(d04 + d14 + d24 + d34))
    : quadratic x0 x1 x2 x3 x4 d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 l0 l1 l2 l3 l4 =
      (1-T)*(5/6)*(l0^2 + l1^2 + l2^2 + l3^2 + l4^2-(l0 + l1 + l2 + l3 + l4)^2/5)
      + triangleEnergy d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 l0 l1 l2 l3 l4 := by
  rw [h0,h1,h2,h3,h4,hT]
  unfold quadratic triangleEnergy
  ring

/-- All terms in the second part are nonnegative for feasible pair slacks. -/
theorem triangleEnergy_nonneg (d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 l0 l1 l2 l3 l4 : ℝ)
    (hd01 : 0 ≤ d01)
    (hd02 : 0 ≤ d02)
    (hd03 : 0 ≤ d03)
    (hd04 : 0 ≤ d04)
    (hd12 : 0 ≤ d12)
    (hd13 : 0 ≤ d13)
    (hd14 : 0 ≤ d14)
    (hd23 : 0 ≤ d23)
    (hd24 : 0 ≤ d24)
    (hd34 : 0 ≤ d34)
    : 0 ≤ triangleEnergy d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 l0 l1 l2 l3 l4 := by
  unfold triangleEnergy
  positivity

/-- In a nonzero sum-zero Gram kernel direction, total slack cannot be
less than one. This is the positivity half of Lemma 9. -/
theorem total_slack_ge_one (x0 x1 x2 x3 x4 d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 l0 l1 l2 l3 l4 : ℝ)
    (T : ℝ) (hT : T = d01 + d02 + d03 + d04 + d12 + d13 + d14 + d23 + d24 + d34)
    (h0 : x0 = (2+T)/3-(d01 + d02 + d03 + d04))
    (h1 : x1 = (2+T)/3-(d01 + d12 + d13 + d14))
    (h2 : x2 = (2+T)/3-(d02 + d12 + d23 + d24))
    (h3 : x3 = (2+T)/3-(d03 + d13 + d23 + d34))
    (h4 : x4 = (2+T)/3-(d04 + d14 + d24 + d34))
    (hd01 : 0 ≤ d01)
    (hd02 : 0 ≤ d02)
    (hd03 : 0 ≤ d03)
    (hd04 : 0 ≤ d04)
    (hd12 : 0 ≤ d12)
    (hd13 : 0 ≤ d13)
    (hd14 : 0 ≤ d14)
    (hd23 : 0 ≤ d23)
    (hd24 : 0 ≤ d24)
    (hd34 : 0 ≤ d34)
    (hs : l0 + l1 + l2 + l3 + l4=0)
    (hn : 0 < l0^2 + l1^2 + l2^2 + l3^2 + l4^2)
    (hk : quadratic x0 x1 x2 x3 x4 d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 l0 l1 l2 l3 l4=0) : 1 ≤ T := by
  have h := quadratic_decomposition x0 x1 x2 x3 x4 d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 l0 l1 l2 l3 l4 T hT h0 h1 h2 h3 h4
  have hE := triangleEnergy_nonneg d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 l0 l1 l2 l3 l4 hd01 hd02 hd03 hd04 hd12 hd13 hd14 hd23 hd24 hd34
  rw [hs] at h
  norm_num at h
  by_contra! hlt
  have hp : 0 < (1-T)*(5/6)*(l0^2 + l1^2 + l2^2 + l3^2 + l4^2) :=
    mul_pos (mul_pos (sub_pos.mpr hlt) (by norm_num)) hn
  linarith only [hk,h,hE,hp]

/-- The trace estimate from Lemma 10, once stationarity and the
trace identities have been established. It proves the sign of the stress. -/
theorem stress_trace_neg (F T W R κ : ℝ)
    (hF : 0<F) (hT : 1<T) (hW : 0≤W)
    (hR : 25 ≤ F*R) (hbound : F^2 ≤ 5*(10-T)/3)
    (htrace : (5/6)*κ = F-W/3-2*R/3) : κ<0 := by
  have hF2 : F^2 < 50/3 := by linarith
  have hprod : F*W ≥ 0 := mul_nonneg hF.le hW
  have hm := congrArg (fun x : ℝ => F*x) htrace
  by_contra! hn
  have hpos := mul_nonneg hF.le hn
  nlinarith only [hF2,hprod,hm,hpos,hR]

#print axioms quadratic_decomposition
#print axioms total_slack_ge_one
#print axioms stress_trace_neg
end C53Gram
