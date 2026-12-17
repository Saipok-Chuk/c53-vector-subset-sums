import C53ExactGraphInputs
import Mathlib.Tactic.LinearCombination

/-! Recover the singleton weights and paper formula (S) directly from the
actual critical-set multipliers. No graph-specific stationarity is assumed. -/
open scoped BigOperators Matrix
noncomputable section
namespace C53SingletonStress
open C53Reduction C53Existence C53KKT C53KKTGram C53SecondOrder
open C53RankBridge C53StressInputs C53ActualGram C53ForbiddenGraphs C53KernelClosure C53GraphLift
abbrev Z := ZeroSum E3
set_option maxHeartbeats 4000000

private theorem sum5 {A : Type*} [AddCommMonoid A] (f : I → A) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;> rfl

private theorem mass_cases' (v : Z) (s : K v 0) : mass v 0 s=1 ∨ mass v 0 s=2 := by
  rcases s.val.property with h|h
  · left; simp [mass,h]
  · right; simp [mass,h]

private theorem incidence_total (v : Z) (s : K v 0) : ∑ j, χ v 0 s j=mass v 0 s := by
  classical
  calc
    _ = ∑ j ∈ s.val.val, χ v 0 s j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s.val.val)
      intro j _ hj
      simp [χ,incidence,hj]
    _ = ∑ _j ∈ s.val.val, (1:ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [χ,incidence,hj]
    _ = _ := by simp [mass]

/-- This sum picks out precisely the singleton multiplier at index i. -/
def singleWeight (v : Z) (w : K v 0 → ℝ) (i : I) : ℝ :=
  ∑ s, w s*χ v 0 s i*(2-mass v 0 s)

theorem singleWeight_nonneg (v : Z) (w : K v 0 → ℝ) (hw : ∀ s, 0≤w s) (i : I) :
    0≤singleWeight v w i := by
  classical
  apply Finset.sum_nonneg
  intro s _
  have hi : 0≤χ v 0 s i := by by_cases h : i∈s.val.val <;> simp [χ,incidence,h]
  have hm : 0≤2-mass v 0 s := by rcases mass_cases' v s with h|h <;> rw [h] <;> norm_num
  exact mul_nonneg (mul_nonneg (hw s) hi) hm

theorem singleWeight_strict (v : Z) (w : K v 0 → ℝ) (i : I) (hi : ‖v.val i‖<1) :
    singleWeight v w i=0 := by
  classical
  apply Finset.sum_eq_zero
  intro s _
  rcases mass_cases' v s with hm|hm
  · by_cases hmem : i∈s.val.val
    · exfalso
      have hc : s.val.val.card=1 := by
        change (s.val.val.card : ℝ)=1 at hm
        exact_mod_cast hm
      have hs : ({i}:Finset I) ⊆ s.val.val := Finset.singleton_subset_iff.mpr hmem
      have he : ({i}:Finset I)=s.val.val := Finset.eq_of_subset_of_card_le hs (by simp [hc])
      have h := s.property.1
      change ‖subsetSum v.val s.val.val‖^2=1 at h
      rw [← he] at h
      have hsq : ‖v.val i‖^2=1 := by simpa [subsetSum] using h
      nlinarith only [hsq,mul_pos (sub_pos.mpr hi) (show 0<1+‖v.val i‖ by positivity)]
    · simp [χ,incidence,hmem]
  · rw [hm]; ring

theorem singleWeight_Q (v : Z) (w : K v 0 → ℝ) (i : I) :
    singleWeight v w i=2*Q (χ v 0) w i i-∑ j, Q (χ v 0) w i j := by
  classical
  have hdiag : Q (χ v 0) w i i=∑ s, w s*χ v 0 s i := by
    unfold Q
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : i∈s.val.val <;> simp [χ,incidence,h]
  have hrow : (∑ j, Q (χ v 0) w i j)=∑ s, w s*χ v 0 s i*mass v 0 s := by
    unfold Q
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.mul_sum,incidence_total]
  rw [hdiag,hrow]
  unfold singleWeight
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _; ring

/-- Intrinsic singleton relation in (S), for every actual stationary system. -/
theorem singleton_relation (v : Z) (w : K v 0 → ℝ) (l η : I → ℝ) (τ : ℝ)
    (hl : ∑ i, l i=0)
    (h : ∀ i j, Q (χ v 0) w i j-D v.val i j=η i+η j-τ*l i*l j) (i : I) :
    1/‖v.val i‖=singleWeight v w i+η i+(∑ j,η j)+2*τ*(l i)^2 := by
  have hd : Q (χ v 0) w i i-1/‖v.val i‖=η i+η i-τ*l i*l i := by simpa [D] using h i i
  have hsum : (∑ j : I, (Q (χ v 0) w i j-D v.val i j))=∑ j : I, (η i+η j-τ*l i*l j) := by
    apply Finset.sum_congr rfl
    intro j _
    exact h i j
  have hD : (∑ j, D v.val i j)=1/‖v.val i‖ := by
    classical
    rw [Finset.sum_eq_single i]
    · simp [D]
    · intro j _ hji
      simp [D, Ne.symm hji]
    · simp
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,hl,mul_zero] at hsum
  rw [hD] at hsum
  rw [singleWeight_Q]
  linear_combination hsum - 2 * hd

/-- One simultaneous actual stress system, with all complementarity facts. -/
theorem actual_singleton_stress (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val) :
    ∃ l η σ : I → ℝ, ∃ τ : ℝ, 0<τ ∧ NoTriple l ∧ (∑ i,l i)=0 ∧ coordMatrix v.val *ᵥ l=0 ∧
      (∀ i, 0≤σ i) ∧ (∀ i, ‖v.val i‖<1 → σ i=0) ∧
      (∀ i j, i≠j → 0≤η i+η j-τ*l i*l j) ∧
      (∀ i j, actualGraph v i j=true → η i+η j=τ*l i*l j) ∧
      (∀ i, 1/‖v.val i‖=σ i+η i+(∑ j,η j)+2*τ*(l i)^2) := by
  obtain ⟨_,l,hker,hl,hn,hkl,hno⟩ := kernel_at_maximum v hm
  have hp := C53FeasibleFamily.positive_at_maximum v.val hm
  obtain ⟨w,hw,hs⟩ := c53_first_order v hm hp
  obtain ⟨τ,hτ,η,hη⟩ := actual_signed_stress v 0 w l hm.1 hp hker hl hn hkl hw hs
  refine ⟨l,η,singleWeight v w,τ,hτ,hno,hl,hkl,singleWeight_nonneg v w hw,singleWeight_strict v w,?_,?_,singleton_relation v w l η τ hl hη⟩
  · intro i j hij
    have he : Q (χ v 0) w i j=η i+η j-τ*l i*l j := by simpa [D,hij] using hη i j
    rw [← he]
    unfold Q
    apply Finset.sum_nonneg
    intro s _
    have hi : 0≤χ v 0 s i := by
      classical
      by_cases h : i∈s.val.val <;> simp [χ,incidence,h]
    have hj : 0≤χ v 0 s j := by
      classical
      by_cases h : j∈s.val.val <;> simp [χ,incidence,h]
    exact mul_nonneg (mul_nonneg (hw s) hi) hj
  · intro i j hg
    obtain ⟨hij,hi⟩ := (edge_iff v i j).mp hg
    have he : Q (χ v 0) w i j=η i+η j-τ*l i*l j := by simpa [D,hij] using hη i j
    rw [inactive_Q_zero v 0 w i j hij hi] at he
    linarith only [he]

/-- Algebra of the affine stress transformation in the two triangle and
bull arguments; the shift need not preserve the centered condition. -/
theorem affine_singleton (l e : I → ℝ) (a b : ℝ) (hl : ∑ i,l i=0) (i : I) :
    let y := fun j => a*l j+b
    let H := fun j => a^2*e j+a*b*l j+b^2/2
    H i+(∑ j,H j)+2*(y i)^2-y i*(∑ j,y j)=
      a^2*(e i+(∑ j,e j)+2*(l i)^2) := by
  dsimp only
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hl,mul_zero]
  ring

/-- Fork reciprocal equations, with actual nonnegative singleton and pair
coefficients. These are the three scalar equalities needed for beta/gamma. -/
theorem fork_reciprocals (l η : I → ℝ) (τ : ℝ) (φ : I → ℝ)
    (hl : ∑ i,l i=0)
    (h01 : η 0+η 1=τ*l 0*l 1) (h12 : η 1+η 2=τ*l 1*l 2)
    (h13 : η 1+η 3=τ*l 1*l 3) (h34 : η 3+η 4=τ*l 3*l 4)
    (hφ : ∀ i, φ i=η i+(∑ j,η j)+2*τ*(l i)^2) :
    φ 1=τ*(l 1-l 3)*(l 1-l 4) ∧
    φ 4=τ*(l 1-l 4)*(l 0+l 2-l 3-l 4) ∧
    (η 1+η 4-τ*l 1*l 4)+φ 3=τ*(l 1-l 3)*(l 0+l 2-l 3-l 4) := by
  simp only [sum5] at hl hφ
  have f1 := hφ 1
  have f3 := hφ 3
  have f4 := hφ 4
  have hls := congrArg (fun t : ℝ => τ*l 1*t) hl
  have hls3 := congrArg (fun t : ℝ => τ*l 3*t) hl
  have hls4 := congrArg (fun t : ℝ => τ*l 4*t) hl
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [h01,h12,h13,h34,f1,f3,f4,hls,hls3,hls4]

/-- Actual fork singleton reciprocals: strictness of indices 1,3,4 is
proved from the slack identities, not assumed. -/
theorem actual_fork_reciprocals (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=fork) :
    ∃ l η : I → ℝ, ∃ τ : ℝ, 0<τ ∧ NoTriple l ∧ (∑ i,l i)=0 ∧ coordMatrix v.val *ᵥ l=0 ∧
      1/‖v.val 1‖=τ*(l 1-l 3)*(l 1-l 4) ∧
      1/‖v.val 4‖=τ*(l 1-l 4)*(l 0+l 2-l 3-l 4) ∧
      (η 1+η 4-τ*l 1*l 4)+1/‖v.val 3‖=τ*(l 1-l 3)*(l 0+l 2-l 3-l 4) ∧
      0≤η 1+η 4-τ*l 1*l 4 := by
  obtain ⟨l,η,σ,τ,hτ,hno,hl,hkl,hσ,hstrict,hpair,hz,hrec⟩ := actual_singleton_stress v hm
  obtain ⟨_,h14,h43⟩ := C53ExactGraphInputs.fork_slack v hm hg
  have ht := strict_slack_at_maximum v hm
  have hc := C53ExactGraphInputs.slack_positive v hm.1 1 3 (by rw [hg]; decide)
  unfold C53Slack.x at h14 h43
  have hx1 : ‖v.val 1‖<1 := by
    by_contra! hn
    have hh := mul_nonneg (sub_nonneg.mpr hn) (show 0≤‖v.val 1‖+1 by positivity)
    nlinarith only [hh,h14,ht,sq_nonneg ‖v.val 4‖]
  have hx4 : ‖v.val 4‖<1 := by
    by_contra! hn
    have hh := mul_nonneg (sub_nonneg.mpr hn) (show 0≤‖v.val 4‖+1 by positivity)
    nlinarith only [hh,h14,ht,sq_nonneg ‖v.val 1‖]
  have hx3 : ‖v.val 3‖<1 := by
    by_contra! hn
    have hh := mul_nonneg (sub_nonneg.mpr hn) (show 0≤‖v.val 3‖+1 by positivity)
    have hh4 := mul_pos (sub_pos.mpr hx4) (show 0<‖v.val 4‖+1 by positivity)
    nlinarith only [hh,hh4,h43,hc]
  let φ : I → ℝ := fun i => 1/‖v.val i‖-σ i
  have hφ : ∀ i, φ i=η i+(∑ j,η j)+2*τ*(l i)^2 := by
    intro i
    dsimp [φ]
    linarith only [hrec i]
  obtain ⟨h1,h4,h3⟩ := fork_reciprocals l η τ φ hl
    (hz 0 1 (by rw [hg]; decide)) (hz 1 2 (by rw [hg]; decide))
    (hz 1 3 (by rw [hg]; decide)) (hz 3 4 (by rw [hg]; decide)) hφ
  dsimp [φ] at h1 h4 h3
  rw [hstrict 1 hx1,sub_zero] at h1
  rw [hstrict 4 hx4,sub_zero] at h4
  rw [hstrict 3 hx3,sub_zero] at h3
  exact ⟨l,η,τ,hτ,hno,hl,hkl,h1,h4,h3,hpair 1 4 (by decide)⟩

#print axioms actual_singleton_stress
#print axioms affine_singleton
#print axioms fork_reciprocals
#print axioms actual_fork_reciprocals
end C53SingletonStress
