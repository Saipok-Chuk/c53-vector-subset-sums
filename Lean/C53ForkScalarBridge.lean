import C53ForkClosure
import Mathlib.Tactic.LinearCombination

/-! Lemma 14, scalar bridge from the geometric projection identities to the
certified endpoint contradiction. These are intermediate scalar hypotheses,
not extra assumptions of the original theorem. -/
noncomputable section
namespace C53ForkScalarBridge

/-- All the paper's scalar substitutions after the projection onto D-perp. -/
theorem impossible (β γ r u x3 x4 c k2 : ℝ)
    (hβ : 0<β) (hγ : 0<γ) (hr : 0<r) (hru : r<4*u)
    (hc : 0<c) (hstrict : r+x4<1) (hx3pos : 0<x3)
    (hcdef : c=(β-γ)*(4*u-r)) (hsdef : 1-x4=(β+γ)*r)
    (hx4 : x4=β^2*r) (hx3 : x3=2*u-1/2) (h43 : x4=x3+c)
    (h3 : γ^2*r≤x3) (hk : k2=1/4-u*(β-γ)^2-β*γ*r)
    (hbound : 4*(1-u)*k2≤(u-1/4)^2) : False := by
  let e := β-γ
  let s := β+γ
  let w := s-1
  let J := β^2+s
  let B := C53ForkClosure.B e
  let A := J+2*β^2+2*e
  let Z := (A-J*B)/2
  let G := 1-β^2-2*γ^2
  let Q := (1+e)*G+(1-e)*B*w
  let x := u-1/4
  have he : 0<e := by
    by_contra! hn
    have h := mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hru.le)
    change c=e*(4*u-r) at hcdef
    linarith only [h,hcdef,hc]
  have hs : 1<s := by
    change 1-x4=s*r at hsdef
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hr.le
    linarith only [hh,hsdef,hstrict]
  have hw : 0≤w := sub_nonneg.mpr hs.le
  have hJ : 0<J := by dsimp [J]; positivity
  have hB : 0<B := by change 0<1+2*e; linarith
  have hJr : J*r=1 := by
    change 1-x4=s*r at hsdef
    dsimp [J]; nlinarith only [hsdef,hx4]
  have hrJ : r=1/J := (eq_div_iff hJ.ne').2 (by linarith only [hJr])
  have huA : 4*J*B*u=A := by
    change c=e*(4*u-r) at hcdef
    have h := congrArg (fun z : ℝ => 2*J*z) h43
    rw [hx4,hx3,hcdef] at h
    have h1 := congrArg (fun z : ℝ => (2*β^2+2*e)*z) hJr
    dsimp [B,C53ForkClosure.B,A]
    nlinarith only [h,h1]
  have hxZ : 2*J*B*x=Z := by dsimp [x,Z]; nlinarith only [huA]
  have hZ : Z-γ^2*B=e*G := by dsimp [Z,A,J,B,C53ForkClosure.B,G,e,s]; ring
  have hGA : (1+s)*B-A=G := by dsimp [s,B,C53ForkClosure.B,A,J,e,G]; ring
  have hx : 0<x := by dsimp [x]; linarith only [hx3,hx3pos]
  have hG : 0≤G := by
    have h := mul_nonneg (show 0≤J*B by positivity) (sub_nonneg.mpr h3)
    have h1 := congrArg (fun z : ℝ => γ^2*B*z) hJr
    have h2 : x3=2*x := by dsimp [x]; linarith only [hx3]
    rw [h2] at h
    have h3' : 0≤e*G := by nlinarith only [h,h1,hxZ,hZ]
    by_contra! hh
    exact (not_lt_of_ge h3') (mul_neg_of_pos_of_neg he hh)
  have hβhalf : 1/2<β := by dsimp [s] at hs; dsimp [e] at he; linarith
  have hβ1 : β<1 := by
    by_contra! h
    have h1 := mul_nonneg (sub_nonneg.mpr h) (show 0≤β+1 by positivity)
    have h2 := sq_pos_of_pos hγ
    dsimp [G] at hG
    nlinarith only [hG,h1,h2]
  have he1 : e<1 := by dsimp [e]; linarith
  have huBound : 4*u≤r*(1+s) := by
    have hh := mul_nonneg (show 0≤B by positivity) (show 0≤J by positivity)
    have h1 := congrArg (fun z : ℝ => (1+s)*B*z) hJr
    have hn : 0≤J*B*(r*(1+s)-4*u) := by nlinarith only [huA,hGA,h1,hG]
    by_contra! hn'
    exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg (mul_pos hJ hB) (sub_neg.mpr hn'))
  have hβsq : 1/4<β^2 := by nlinarith only [mul_pos (sub_pos.mpr hβhalf) (show 0<β+1/2 by positivity)]
  have hJgt : 1+β^2<J := by dsimp [J]; linarith only [hs]
  have hrbound : r*(1+β^2)<1 := by
    have hh := mul_pos (sub_pos.mpr hJgt) hr
    nlinarith only [hh,hJr]
  have hfrac : r*(1-β^2)<3/5 := by
    have h1 : 0<1-β^2 := by nlinarith only [mul_pos (sub_pos.mpr hβ1) (show 0<1+β by positivity)]
    have h2 : 5*(1-β^2)<3*(1+β^2) := by linarith only [hβsq]
    have h3 := mul_lt_mul_of_pos_right h2 hr
    linarith only [h3,hrbound]
  have hu' : 4*u<8/5 := by
    have heq : (β^2+s)*r=1 := hJr
    nlinarith only [huBound,heq,hfrac]
  have hx' : x<3/20 := by dsimp [x]; linarith only [hu']
  have hu : 3/5<1-u := by linarith only [hu']
  have hG' : C53ForkClosure.G e w=G := by
    dsimp [C53ForkClosure.G,e,w,s,G]; ring
  have hkQ : 4*J*B*k2=(1+e)*Q := by
    have h := congrArg (fun z : ℝ => 4*J*B*z) hk
    change 4*J*B*k2=4*J*B*(1/4-u*e^2-β*γ*r) at h
    have h1 := congrArg (fun z : ℝ => e^2*z) huA
    have h2 := congrArg (fun z : ℝ => 4*B*β*γ*z) hJr
    have hpoly : J*B-A*e^2-4*β*γ*B=(1+e)*Q := by
      dsimp [J,B,A,Q,e,w,s,G,C53ForkClosure.B]; ring
    nlinarith only [h,h1,h2,hpoly]
  have hD : C53ForkClosure.D e w=6*(1+e)*Q-2*Z := by
    dsimp [C53ForkClosure.D,C53ForkClosure.Cg,C53ForkClosure.Cw,C53ForkClosure.D0,
      C53ForkClosure.G,C53ForkClosure.B,Q,Z,J,A,B,G,e,w,s]; ring
  exact C53ForkClosure.fork_final e w u x k2 J Z Q he he1 hw
    (by rw [hG']; exact hG) hJ hx hu hx' hD hxZ hkQ hbound

#print axioms impossible
end C53ForkScalarBridge
