import C53ActualGraphFrames
import C53SingletonStress
import Mathlib.Tactic.LinearCombination

/-! Paper Lemma 15, first-order part. Project the rank-one stress onto
 the W and D axes of the manuscript's four-cross frame. -/
open scoped BigOperators Matrix
noncomputable section
namespace C53Lemma15Stationarity
open C53Reduction C53Existence C53KKT C53GraphLift C53ExactGraphInputs
open C53ActualGraphFrames C53GraphGeometry C53GraphArcs C53SingletonStress
abbrev Z := ZeroSum E3
set_option maxHeartbeats 8000000

private theorem sum5 {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    (∑ i, f i)=f 0+(f 1+(f 2+(f 3+f 4))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;> rfl
private theorem dot3 (x y : V3) : dot x y=x 0*y 0+x 1*y 1+x 2*y 2 := by
  simp only [dot,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change x 0*y 0+(x 1*y 1+x 2*y 2)=_
  ring
private theorem sq3 (x : V3) : C53GraphGeometry.sq x=x 0*x 0+x 1*x 1+x 2*x 2 := dot3 x x
private theorem dot_symm (x y : V3) : dot x y=dot y x := by
  simp only [dot3]; ring
private theorem sq_nonneg_raw (x : V3) : 0≤C53GraphGeometry.sq x := by
  rw [sq3]
  nlinarith only [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
private theorem sq_zero_raw (x : V3) (h : C53GraphGeometry.sq x=0) : x=0 := by
  rw [sq3] at h
  have h0 : x 0=0 := sq_eq_zero_iff.mp (by nlinarith only [h,sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)] : (x 0)^2=0)
  have h1 : x 1=0 := sq_eq_zero_iff.mp (by nlinarith only [h,sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)] : (x 1)^2=0)
  have h2 : x 2=0 := sq_eq_zero_iff.mp (by nlinarith only [h,sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)] : (x 2)^2=0)
  funext k; fin_cases k
  · exact h0
  · exact h1
  · exact h2
private theorem normraw (v : Z) (i : Fin 5) : C53GraphGeometry.sq (raw v i)=‖v.val i‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [C53GraphGeometry.sq,dot,raw,pow_two]
private theorem pairraw (v : Z) (i j : Fin 5) : C53GraphGeometry.sq (raw v i+raw v j)=‖v.val i+v.val j‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [C53GraphGeometry.sq,dot,raw,pow_two]

def weight (l η : Fin 5 → ℝ) (τ : ℝ) (i j : Fin 5) : ℝ := η i+η j-τ*l i*l j

/-- The column-force equation, as a scalar projection of (S). The
 diagonal is subtracted twice so that only the pair weights remain. -/
theorem balance (l η σ R f : Fin 5 → ℝ) (τ : ℝ)
    (hl : ∑ i,l i=0) (hf : ∑ i,f i=0) (hk : ∑ i,l i*f i=0)
    (hR : ∀ i, R i=σ i+η i+(∑ j,η j)+2*τ*(l i)^2) (i : Fin 5) :
    (σ i-R i)*f i+(∑ j,weight l η τ i j*(f i+f j))-
      2*weight l η τ i i*f i=∑ j,η j*f j := by
  have hi := hR i
  simp only [sum5,weight] at hl hf hk hi ⊢
  linear_combination -f i*hi+η i*hf-τ*l i*hk-τ*l i*f i*hl

/-- Specialize stationarity to the three vertices of the triangle.
 Every pair incident at vertex zero, and pair 12, is inactive. -/
theorem triangle_balance (l η σ R f : Fin 5 → ℝ) (τ : ℝ)
    (hl : ∑ i,l i=0) (hf : ∑ i,f i=0) (hk : ∑ i,l i*f i=0)
    (hR : ∀ i, R i=σ i+η i+(∑ j,η j)+2*τ*(l i)^2)
    (h01 : weight l η τ 0 1=0) (h02 : weight l η τ 0 2=0)
    (h03 : weight l η τ 0 3=0) (h04 : weight l η τ 0 4=0)
    (h12 : weight l η τ 1 2=0) :
    let C := (σ 0-R 0)*f 0
    (σ 1-R 1)*f 1+weight l η τ 1 3*(f 1+f 3)+weight l η τ 1 4*(f 1+f 4)=C ∧
    (σ 2-R 2)*f 2+weight l η τ 2 3*(f 2+f 3)+weight l η τ 2 4*(f 2+f 4)=C := by
  have hsymm (i j : Fin 5) : weight l η τ i j=weight l η τ j i := by unfold weight; ring
  have g0 := balance l η σ R f τ hl hf hk hR 0
  have g1 := balance l η σ R f τ hl hf hk hR 1
  have g2 := balance l η σ R f τ hl hf hk hR 2
  simp only [sum5] at g0 g1 g2
  rw [h01,h02,h03,h04] at g0
  rw [hsymm 1 0,h01,h12] at g1
  rw [hsymm 2 0,h02,hsymm 2 1,h12] at g2
  dsimp only
  constructor <;> nlinarith only [g0,g1,g2]

/-- Raw-coordinate projection preserves both the zero sum and the actual kernel. -/
theorem projected_sums (v : Z) (l : Fin 5 → ℝ) (T : V3)
    (hk : C53StressInputs.coordMatrix v.val *ᵥ l=0) :
    (∑ i,dot (raw v i) T)=0 ∧ (∑ i,l i*dot (raw v i) T)=0 := by
  have h0 (k : Fin 3) : (∑ i,raw v i k)=0 := C53StressInputs.coord_zero_sum v k
  have h1 (k : Fin 3) : (∑ i,l i*raw v i k)=0 := by
    have hh := congrFun hk k
    change (∑ i,C53StressInputs.coordMatrix v.val k i*l i)=0 at hh
    simpa [C53StressInputs.coordMatrix,raw,mul_comm] using hh
  have z0 := congrArg (fun x : ℝ => x*T 0) (h0 0)
  have z1 := congrArg (fun x : ℝ => x*T 1) (h0 1)
  have z2 := congrArg (fun x : ℝ => x*T 2) (h0 2)
  have k0 := congrArg (fun x : ℝ => x*T 0) (h1 0)
  have k1 := congrArg (fun x : ℝ => x*T 1) (h1 1)
  have k2 := congrArg (fun x : ℝ => x*T 2) (h1 2)
  simp only [sum5,dot3,mul_zero] at z0 z1 z2 k0 k1 k2 ⊢
  constructor
  · linear_combination z0+z1+z2
  · linear_combination k0+k1+k2

/-- The actual frame identities and strict singleton layers of Lemma 15. -/
theorem actual_frame (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=leaves) :
    ∃ W D E B : V3, raw v=triangleTuple W D E B ∧
      dot W D=0 ∧ dot W E=0 ∧ dot D E=0 ∧
      C53GraphGeometry.sq W+C53GraphGeometry.sq D+C53GraphGeometry.sq E=1 ∧
      C53GraphGeometry.sq B=1/4 ∧ 0<C53GraphGeometry.sq W ∧
      0<C53GraphGeometry.sq D ∧ 0<C53GraphGeometry.sq E ∧
      C53GraphGeometry.sq W/2<dot W B ∧
      ‖v.val 1‖<1 ∧ ‖v.val 2‖<1 := by
  obtain ⟨W,D,E,B,hrep,hWD,hWE,hDE,hframe⟩ := triangle_frame v (Or.inl hg)
  have h34 := slack_zero v 3 4 (by decide) (by rw [hg]; decide)
  have hb := pairraw v 3 4
  rw [hrep] at hb
  change C53GraphGeometry.sq (B+E+(B-E))=‖v.val 3+v.val 4‖^2 at hb
  unfold C53Slack.delta at h34
  have hB : C53GraphGeometry.sq B=1/4 := by
    simp only [sq3,Pi.add_apply,Pi.sub_apply] at hb ⊢
    nlinarith only [hb,h34]
  have h12 := slack_positive v hm.1 1 2 (by rw [hg]; decide)
  have h12' := pairraw v 1 2
  rw [hrep] at h12'
  change C53GraphGeometry.sq (W-B+D+(W-B-D))=‖v.val 1+v.val 2‖^2 at h12'
  unfold C53Slack.delta at h12
  have hC : C53GraphGeometry.sq W/2<dot W B := by
    simp only [dot3,sq3,Pi.add_apply,Pi.sub_apply] at h12' hB ⊢
    nlinarith only [h12,h12',hB]
  have hW : 0<C53GraphGeometry.sq W := by
    have h := normraw v 0
    rw [hrep] at h
    change C53GraphGeometry.sq (-(2:ℝ) • W)=‖v.val 0‖^2 at h
    simp only [sq3,Pi.smul_apply,smul_eq_mul] at h ⊢
    nlinarith only [h,sq_pos_of_pos (C53FeasibleFamily.positive_at_maximum v.val hm 0)]
  have hdne (i j : Fin 5) (hij : i≠j) : raw v i≠raw v j := by
    intro h
    have he : v.val i=v.val j := by
      ext k
      exact congrFun h k
    have hdep : (1:ℝ) • v.val i+(-1:ℝ) • v.val j=0 := by rw [he]; simp
    have habs := C53Nondegenerate.independent_pair v.val hm i j hij 1 (-1) hdep
    norm_num at habs
  have hD : 0<C53GraphGeometry.sq D := by
    by_contra! hn
    have h := sq_zero_raw D (le_antisymm hn (sq_nonneg_raw D))
    apply hdne 1 2 (by decide)
    rw [hrep,h]
    simp [triangleTuple]
  have hE : 0<C53GraphGeometry.sq E := by
    by_contra! hn
    have h := sq_zero_raw E (le_antisymm hn (sq_nonneg_raw E))
    apply hdne 3 4 (by decide)
    rw [hrep,h]
    simp [triangleTuple]
  have strict (i : Fin 5) (hi : i=1 ∨ i=2) : ‖v.val i‖<1 := by
    have hp : 0<C53Slack.delta v.val 0 i := by
      apply slack_positive v hm.1 0 i
      rcases hi with h|h <;> subst i <;> rw [hg] <;> decide
    have hp' := pairraw v 0 i
    have hs := normraw v i
    have hh : ‖v.val 0+v.val i‖^2=‖v.val i‖^2+4*dot W B := by
      rw [← hp',← hs,hrep]
      rcases hi with h|h
      · subst i
        change C53GraphGeometry.sq (-(2:ℝ) • W+(W-B+D))=
          C53GraphGeometry.sq (W-B+D)+4*dot W B
        simp only [sq3,dot3,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hWD ⊢
        nlinarith only [hWD]
      · subst i
        change C53GraphGeometry.sq (-(2:ℝ) • W+(W-B-D))=
          C53GraphGeometry.sq (W-B-D)+4*dot W B
        simp only [sq3,dot3,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hWD ⊢
        nlinarith only [hWD]
    unfold C53Slack.delta at hp
    by_contra! hn
    nlinarith only [hp,hh,hC,hW,mul_nonneg (sub_nonneg.mpr hn) (show 0≤‖v.val i‖+1 by positivity)]
  exact ⟨W,D,E,B,hrep,hWD,hWE,hDE,hframe,hB,hW,hD,hE,hC,strict 1 (Or.inl rfl),strict 2 (Or.inr rfl)⟩

/-- The manuscript's four coordinate stationarity equations, directly
 from the same actual stress system. Here Z2=z², D2=d², C=zc, A=da.
 K=zβ is the common force projected onto W, with the force sign
 chosen as Q-D. This avoids choosing a separate orthonormal basis. -/
theorem actual_stationarity (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=leaves) :
    ∃ W D E B : V3, ∃ σ0 q1 q2 : ℝ,
      raw v=triangleTuple W D E B ∧
      dot W D=0 ∧ dot W E=0 ∧ dot D E=0 ∧
      C53GraphGeometry.sq W+C53GraphGeometry.sq D+C53GraphGeometry.sq E=1 ∧
      C53GraphGeometry.sq B=1/4 ∧ 0<C53GraphGeometry.sq W ∧
      0<C53GraphGeometry.sq D ∧ 0<C53GraphGeometry.sq E ∧
      C53GraphGeometry.sq W/2<dot W B ∧ ‖v.val 1‖<1 ∧ ‖v.val 2‖<1 ∧
      0≤σ0 ∧ (‖v.val 0‖<1 → σ0=0) ∧ 0≤q1 ∧ 0≤q2 ∧
      (C53GraphGeometry.sq D-dot B D)/‖v.val 1‖=C53GraphGeometry.sq D*q1 ∧
      (C53GraphGeometry.sq D+dot B D)/‖v.val 2‖=C53GraphGeometry.sq D*q2 ∧
      (C53GraphGeometry.sq W-dot W B)/‖v.val 1‖=
        C53GraphGeometry.sq W*q1-2*(1/‖v.val 0‖-σ0)*C53GraphGeometry.sq W ∧
      (C53GraphGeometry.sq W-dot W B)/‖v.val 2‖=
        C53GraphGeometry.sq W*q2-2*(1/‖v.val 0‖-σ0)*C53GraphGeometry.sq W := by
  obtain ⟨W,D,E,B,hrep,hWD,hWE,hDE,hframe,hB,hW,hD,hE,hC,h1,h2⟩ := actual_frame v hm hg
  obtain ⟨l,η,σ,τ,hτ,hno,hl,hkl,hσ,hσzero,hpair,hzero,hrec⟩ := actual_singleton_stress v hm
  let R : Fin 5 → ℝ := fun i => 1/‖v.val i‖
  let q := weight l η τ
  have hz01 : q 0 1=0 := by dsimp [q,weight]; linarith only [hzero 0 1 (by rw [hg]; decide)]
  have hz02 : q 0 2=0 := by dsimp [q,weight]; linarith only [hzero 0 2 (by rw [hg]; decide)]
  have hz03 : q 0 3=0 := by dsimp [q,weight]; linarith only [hzero 0 3 (by rw [hg]; decide)]
  have hz04 : q 0 4=0 := by dsimp [q,weight]; linarith only [hzero 0 4 (by rw [hg]; decide)]
  have hz12 : q 1 2=0 := by dsimp [q,weight]; linarith only [hzero 1 2 (by rw [hg]; decide)]
  have hσ1 := hσzero 1 h1
  have hσ2 := hσzero 2 h2
  have hpD := projected_sums v l D hkl
  have hpW := projected_sums v l W hkl
  have gD := triangle_balance l η σ R (fun i => dot (raw v i) D) τ hl hpD.1 hpD.2 hrec hz01 hz02 hz03 hz04 hz12
  have gW := triangle_balance l η σ R (fun i => dot (raw v i) W) τ hl hpW.1 hpW.2 hrec hz01 hz02 hz03 hz04 hz12
  let A := dot B D
  let C := dot W B
  let D2 := C53GraphGeometry.sq D
  let Z2 := C53GraphGeometry.sq W
  have hfd : (fun i => dot (raw v i) D)=(![0,D2-A,-D2-A,A,A] : Fin 5 → ℝ) := by
    funext i
    rw [hrep]
    fin_cases i <;>
      simp [triangleTuple,A,D2,dot3,sq3,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;>
      simp only [dot3] at hWD hDE <;> nlinarith only [hWD,hDE]
  have hfw : (fun i => dot (raw v i) W)=(![-2*Z2,Z2-C,Z2-C,C,C] : Fin 5 → ℝ) := by
    funext i
    rw [hrep]
    fin_cases i <;>
      simp [triangleTuple,C,Z2,dot3,sq3,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;>
      simp only [dot3] at hWD hWE <;> nlinarith only [hWD,hWE]
  have pD0 : dot (raw v 0) D=0 := congrFun hfd 0
  have pD1 : dot (raw v 1) D=D2-A := congrFun hfd 1
  have pD2 : dot (raw v 2) D=-D2-A := congrFun hfd 2
  have pD3 : dot (raw v 3) D=A := congrFun hfd 3
  have pD4 : dot (raw v 4) D=A := congrFun hfd 4
  change (σ 1-R 1)*dot (raw v 1) D+q 1 3*(dot (raw v 1) D+dot (raw v 3) D)+q 1 4*(dot (raw v 1) D+dot (raw v 4) D)=(σ 0-R 0)*dot (raw v 0) D ∧
    (σ 2-R 2)*dot (raw v 2) D+q 2 3*(dot (raw v 2) D+dot (raw v 3) D)+q 2 4*(dot (raw v 2) D+dot (raw v 4) D)=(σ 0-R 0)*dot (raw v 0) D at gD
  rw [pD0,pD1,pD2,pD3,pD4,hσ1,hσ2] at gD
  have pW0 : dot (raw v 0) W=-2*Z2 := congrFun hfw 0
  have pW1 : dot (raw v 1) W=Z2-C := congrFun hfw 1
  have pW2 : dot (raw v 2) W=Z2-C := congrFun hfw 2
  have pW3 : dot (raw v 3) W=C := congrFun hfw 3
  have pW4 : dot (raw v 4) W=C := congrFun hfw 4
  change (σ 1-R 1)*dot (raw v 1) W+q 1 3*(dot (raw v 1) W+dot (raw v 3) W)+q 1 4*(dot (raw v 1) W+dot (raw v 4) W)=(σ 0-R 0)*dot (raw v 0) W ∧
    (σ 2-R 2)*dot (raw v 2) W+q 2 3*(dot (raw v 2) W+dot (raw v 3) W)+q 2 4*(dot (raw v 2) W+dot (raw v 4) W)=(σ 0-R 0)*dot (raw v 0) W at gW
  rw [pW0,pW1,pW2,pW3,pW4,hσ1,hσ2] at gW
  obtain ⟨gd1,gd2⟩ := gD
  obtain ⟨gw1,gw2⟩ := gW
  change (0-R 1)*(D2-A)+q 1 3*(D2-A+A)+q 1 4*(D2-A+A)=(σ 0-R 0)*0 at gd1
  change (0-R 2)*(-D2-A)+q 2 3*(-D2-A+A)+q 2 4*(-D2-A+A)=(σ 0-R 0)*0 at gd2
  change (0-R 1)*(Z2-C)+q 1 3*(Z2-C+C)+q 1 4*(Z2-C+C)=(σ 0-R 0)*(-2*Z2) at gw1
  change (0-R 2)*(Z2-C)+q 2 3*(Z2-C+C)+q 2 4*(Z2-C+C)=(σ 0-R 0)*(-2*Z2) at gw2
  refine ⟨W,D,E,B,σ 0,q 1 3+q 1 4,q 2 3+q 2 4,hrep,hWD,hWE,hDE,hframe,hB,hW,hD,hE,hC,h1,h2,hσ 0,hσzero 0,?_,?_,?_,?_,?_,?_⟩
  · exact add_nonneg (hpair 1 3 (by decide)) (hpair 1 4 (by decide))
  · exact add_nonneg (hpair 2 3 (by decide)) (hpair 2 4 (by decide))
  · change (D2-A)/‖v.val 1‖=D2*(q 1 3+q 1 4)
    have hh : (D2-A)*R 1=D2*(q 1 3+q 1 4) := by nlinarith only [gd1]
    simpa only [R,div_eq_mul_inv,one_mul] using hh
  · change (D2+A)/‖v.val 2‖=D2*(q 2 3+q 2 4)
    have hh : (D2+A)*R 2=D2*(q 2 3+q 2 4) := by nlinarith only [gd2]
    simpa only [R,div_eq_mul_inv,one_mul] using hh
  · change (Z2-C)/‖v.val 1‖=Z2*(q 1 3+q 1 4)-2*(R 0-σ 0)*Z2
    have hh : (Z2-C)*R 1=Z2*(q 1 3+q 1 4)-2*(R 0-σ 0)*Z2 := by nlinarith only [gw1]
    simpa only [R,div_eq_mul_inv,one_mul] using hh
  · change (Z2-C)/‖v.val 2‖=Z2*(q 2 3+q 2 4)-2*(R 0-σ 0)*Z2
    have hh : (Z2-C)*R 2=Z2*(q 2 3+q 2 4)-2*(R 0-σ 0)*Z2 := by nlinarith only [gw2]
    simpa only [R,div_eq_mul_inv,one_mul] using hh

/-- Eliminate the two sums of pair weights from the four equations.
 The resulting equations are exactly zβ l₁=zc-z² a/d and
 zβ l₂=zc+z² a/d. -/
theorem stationary_elimination (Z2 D2 A C K L1 L2 q1 q2 : ℝ)
    (hD : 0<D2) (h1 : 0<L1) (h2 : 0<L2) (hq1 : 0≤q1) (hq2 : 0≤q2)
    (hd1 : (D2-A)/L1=D2*q1) (hd2 : (D2+A)/L2=D2*q2)
    (hw1 : (Z2-C)/L1=Z2*q1-K) (hw2 : (Z2-C)/L2=Z2*q2-K) :
    K*L1=C-Z2*A/D2 ∧ K*L2=C+Z2*A/D2 ∧ -D2≤A ∧ A≤D2 := by
  have hd1' := (div_eq_iff h1.ne').mp hd1
  have hd2' := (div_eq_iff h2.ne').mp hd2
  have hw1' := (div_eq_iff h1.ne').mp hw1
  have hw2' := (div_eq_iff h2.ne').mp hw2
  refine ⟨?_,?_,?_,?_⟩
  · have h : D2*(K*L1)+Z2*A=D2*C := by linear_combination D2*hw1'-Z2*hd1'
    have h' : D2*(Z2*A/D2)=Z2*A := by field_simp [hD.ne'] <;> ring
    have hh : D2*(K*L1-(C-Z2*A/D2))=0 := by nlinarith only [h,h']
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hD.ne')
  · have h : D2*(K*L2)-Z2*A=D2*C := by linear_combination D2*hw2'-Z2*hd2'
    have h' : D2*(Z2*A/D2)=Z2*A := by field_simp [hD.ne'] <;> ring
    have hh : D2*(K*L2-(C+Z2*A/D2))=0 := by nlinarith only [h,h']
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hD.ne')
  · nlinarith only [hd2',mul_nonneg (mul_nonneg hD.le hq2) h2.le]
  · nlinarith only [hd1',mul_nonneg (mul_nonneg hD.le hq1) h1.le]

/-- The first-order conclusion of the paper, with z²=|W|² and
 a/d=(B·D)/|D|². All scalar inputs are derived from the actual maximizer. -/
theorem actual_leaves_first_order (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=leaves) :
    ∃ W D E B : V3, ∃ z β : ℝ,
      raw v=triangleTuple W D E B ∧
      dot W D=0 ∧ dot W E=0 ∧ dot D E=0 ∧
      C53GraphGeometry.sq W+C53GraphGeometry.sq D+C53GraphGeometry.sq E=1 ∧
      C53GraphGeometry.sq B=1/4 ∧ 0<z ∧ z=‖v.val 0‖/2 ∧
      C53GraphGeometry.sq W=z^2 ∧ 0<C53GraphGeometry.sq D ∧ 0<C53GraphGeometry.sq E ∧
      C53GraphGeometry.sq W/2<dot W B ∧ ‖v.val 1‖<1 ∧ ‖v.val 2‖<1 ∧
      0<β ∧ (‖v.val 0‖<1 → β=1) ∧
      β*‖v.val 1‖=dot W B/z-z*(dot B D/C53GraphGeometry.sq D) ∧
      β*‖v.val 2‖=dot W B/z+z*(dot B D/C53GraphGeometry.sq D) ∧
      -C53GraphGeometry.sq D≤dot B D ∧ dot B D≤C53GraphGeometry.sq D := by
  obtain ⟨W,D,E,B,σ0,q1,q2,hrep,hWD,hWE,hDE,hframe,hB,hW,hD,hE,hC,h1,h2,hσ0,hσzero,hq1,hq2,hd1,hd2,hw1,hw2⟩ := actual_stationarity v hm hg
  have hp := C53FeasibleFamily.positive_at_maximum v.val hm
  let z := ‖v.val 0‖/2
  have hz : 0<z := by
    change 0 < ‖v.val 0‖ / 2
    exact div_pos (hp 0) (by norm_num)
  have hz2 : C53GraphGeometry.sq W=z^2 := by
    have hh := normraw v 0
    rw [hrep] at hh
    change C53GraphGeometry.sq (-(2:ℝ) • W)=‖v.val 0‖^2 at hh
    simp only [sq3,Pi.smul_apply,smul_eq_mul] at hh ⊢
    dsimp [z]
    nlinarith only [hh]
  let K := 2*(1/‖v.val 0‖-σ0)*C53GraphGeometry.sq W
  obtain ⟨g1,g2,ha1,ha2⟩ := stationary_elimination (C53GraphGeometry.sq W)
    (C53GraphGeometry.sq D) (dot B D) (dot W B) K
    ‖v.val 1‖ ‖v.val 2‖ q1 q2 hD (hp 1) (hp 2) hq1 hq2 hd1 hd2 hw1 hw2
  have hK : 0<K := by
    by_contra! hn
    have h := mul_nonpos_of_nonpos_of_nonneg hn (show 0≤‖v.val 1‖+‖v.val 2‖ by positivity)
    nlinarith only [h,g1,g2,hW,hC]
  let β := K/z
  have hβ : 0<β := div_pos hK hz
  have hβ1 (h : ‖v.val 0‖<1) : β=1 := by
    have h0 := hσzero h
    have hz' : ‖v.val 0‖=2*z := by dsimp [z]; ring
    dsimp only [β,K]
    rw [h0,sub_zero,hz2,hz']
    field_simp [hz.ne'] <;> ring
  have eq1 : β*‖v.val 1‖=dot W B/z-z*(dot B D/C53GraphGeometry.sq D) := by
    dsimp only [β]
    rw [hz2] at g1
    calc
      K/z*‖v.val 1‖=(K*‖v.val 1‖)/z := by ring
      _=(dot W B-z^2*dot B D/C53GraphGeometry.sq D)/z := by rw [g1]
      _=_ := by field_simp [hz.ne',hD.ne'] <;> ring
  have eq2 : β*‖v.val 2‖=dot W B/z+z*(dot B D/C53GraphGeometry.sq D) := by
    dsimp only [β]
    rw [hz2] at g2
    calc
      K/z*‖v.val 2‖=(K*‖v.val 2‖)/z := by ring
      _=(dot W B+z^2*dot B D/C53GraphGeometry.sq D)/z := by rw [g2]
      _=_ := by field_simp [hz.ne',hD.ne'] <;> ring
  exact ⟨W,D,E,B,z,β,hrep,hWD,hWE,hDE,hframe,hB,hz,rfl,hz2,hD,hE,hC,h1,h2,hβ,hβ1,eq1,eq2,ha1,ha2⟩

#print axioms balance
#print axioms triangle_balance
#print axioms projected_sums
#print axioms actual_frame
#print axioms actual_stationarity
#print axioms stationary_elimination
#print axioms actual_leaves_first_order
end C53Lemma15Stationarity
