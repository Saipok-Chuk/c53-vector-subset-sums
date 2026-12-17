import C53KKTGram
import C53SlackStrict
import C53Existence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Connect actual KKT stationarity to the inputs of the rank-one stress
lemma, including both traces, the reciprocal-length bound and total slack.
The rank-three kernel data and positivity of the five lengths remain explicit. -/
open scoped BigOperators Matrix
noncomputable section
namespace C53StressInputs
open C53Reduction C53SecondOrder C53KKT C53KKTGram
open C53RankBridge C53Existence

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev K (v z : ZeroSum E) := Critical B v z

def χ (v z : ZeroSum E) (s : K v z) (i : I) : ℝ := incidence s.val.val i

def stressMatrix (v z : ZeroSum E) (w : K v z → ℝ) : M :=
  fun i j => Q (χ v z) w i j-D v.val i j

def force (v : Tuple E) (S : M) (j : I) : E := ∑ i, S i j • v i

def mass (v z : ZeroSum E) (s : K v z) : ℝ := s.val.val.card

def singleMass (v z : ZeroSum E) (w : K v z → ℝ) : ℝ :=
  ∑ s, w s*(2-mass v z s)

def recip (v : Tuple E) : ℝ := ∑ i, 1/‖v i‖

private theorem mass_cases (v z : ZeroSum E) (s : K v z) :
    mass v z s=1 ∨ mass v z s=2 := by
  rcases s.val.property with h|h
  · left; simp [mass,h]
  · right; simp [mass,h]

private theorem χ_sum (v z : ZeroSum E) (s : K v z) : ∑ i, χ v z s i=mass v z s := by
  classical
  calc
    _ = ∑ i ∈ s.val.val, χ v z s i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s.val.val)
      intro i _ hi
      simp [χ,incidence,hi]
    _ = ∑ _i ∈ s.val.val, (1:ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [χ,incidence,hi]
    _ = _ := by simp [mass]

private theorem χ_sq (v z : ZeroSum E) (s : K v z) (i : I) :
    χ v z s i*χ v z s i=χ v z s i := by
  classical
  by_cases h : i∈s.val.val <;> simp [χ,incidence,h]

private theorem matrix_symm (v z : ZeroSum E) (w : K v z → ℝ) :
    ∀ i j, stressMatrix v z w i j=stressMatrix v z w j i := by
  intro i j
  unfold stressMatrix
  rw [Q_symm (χ v z) w i j]
  by_cases h : i=j
  · subst j; rfl
  · simp [D,h,Ne.symm h]

/-- Bilinear form of the actual incidence matrix. -/
private theorem Q_bilinear (v z y : ZeroSum E) (w : K v z → ℝ) :
    (∑ j, ∑ i, Q (χ v z) w i j*inner ℝ (v.val i) (y.val j))=
      ∑ s : K v z, w s*constraintFirst B v s.val y := by
  classical
  calc
    _ = ∑ j : I, ∑ i : I, ∑ s : K v z,
        w s*χ v z s i*χ v z s j*inner ℝ (v.val i) (y.val j) := by
      unfold Q
      simp_rw [Finset.sum_mul]
    _ = ∑ j : I, ∑ s : K v z, ∑ i : I,
        w s*χ v z s i*χ v z s j*inner ℝ (v.val i) (y.val j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = ∑ s : K v z, ∑ j : I, ∑ i : I,
        w s*χ v z s i*χ v z s j*inner ℝ (v.val i) (y.val j) := by rw [Finset.sum_comm]
    _ = ∑ s : K v z, w s*inner ℝ (∑ i, χ v z s i • v.val i)
        (∑ j, χ v z s j • y.val j) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [inner_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [sum_inner,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_left,real_inner_smul_right]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [show (∑ i, χ v z s i • v.val i)=B s.val v from incidence_sum s.val.val v.val,
          show (∑ j, χ v z s j • y.val j)=B s.val y from incidence_sum s.val.val y.val]
      rfl

private theorem D_bilinear (v y : ZeroSum E) :
    (∑ j, ∑ i, D v.val i j*inner ℝ (v.val i) (y.val j))=objFirst A v y := by
  change _ = ∑ j, inner ℝ (v.val j) (y.val j)/‖v.val j‖
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · simp [D,div_eq_mul_inv,mul_comm]
  · intro i _ hij
    simp [D,hij]
  · simp

/-- The column-force formulation of stationarity on the zero-sum space. -/
theorem stationary_form (v z : ZeroSum E) (w : K v z → ℝ)
    (hs : ∀ y : ZeroSum E, objFirst A v y=∑ s : K v z, w s*constraintFirst B v s.val y) :
    ∀ y : ZeroSum E, (∑ j, inner ℝ (force v.val (stressMatrix v z w) j) (y.val j))=0 := by
  intro y
  calc
    _ = ∑ j : I, ∑ i : I, stressMatrix v z w i j*inner ℝ (v.val i) (y.val j) := by
      unfold force
      simp only [sum_inner,real_inner_smul_left]
    _ = (∑ s : K v z, w s*constraintFirst B v s.val y)-objFirst A v y := by
      unfold stressMatrix
      simp only [sub_mul,Finset.sum_sub_distrib]
      rw [Q_bilinear,D_bilinear]
    _ = 0 := by rw [hs y,sub_self]

/-- Test the first variation against a vector added at j and removed at t.
The five column forces must be the same actual vector. -/
theorem constant_force (v z : ZeroSum E) (w : K v z → ℝ)
    (hs : ∀ y : ZeroSum E, objFirst A v y=∑ s : K v z, w s*constraintFirst B v s.val y) :
    ∀ j t, force v.val (stressMatrix v z w) j=force v.val (stressMatrix v z w) t := by
  classical
  intro j t
  let f := force v.val (stressMatrix v z w)
  let u := f j-f t
  let y : ZeroSum E := ⟨fun i => (if i=j then u else 0)-(if i=t then u else 0), by
    change (∑ i : I, ((if i=j then u else 0)-(if i=t then u else 0)))=0
    rw [Finset.sum_sub_distrib]
    simp⟩
  have h := stationary_form v z w hs y
  change (∑ i : I, inner ℝ (f i) ((if i=j then u else 0)-(if i=t then u else 0)))=0 at h
  simp only [inner_sub_right,Finset.sum_sub_distrib] at h
  have hi (a : I) : (∑ i : I, inner ℝ (f i) (if i=a then u else 0))=inner ℝ (f a) u := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  rw [hi j,hi t,← inner_sub_left] at h
  change inner ℝ u u=0 at h
  rw [real_inner_self_eq_norm_sq] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

private theorem Q_diag (v z : ZeroSum E) (w : K v z → ℝ) :
    (∑ i, Q (χ v z) w i i)=∑ s, w s*mass v z s := by
  unfold Q
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [mul_assoc,χ_sq,← Finset.mul_sum,χ_sum]

private theorem Q_all (v z : ZeroSum E) (w : K v z → ℝ) :
    (∑ i, ∑ j, Q (χ v z) w i j)=∑ s, w s*(mass v z s)^2 := by
  unfold Q
  calc
    _ = ∑ i : I, ∑ s : K v z, ∑ j : I, w s*χ v z s i*χ v z s j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ s : K v z, ∑ i : I, ∑ j : I, w s*χ v z s i*χ v z s j := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [← Finset.mul_sum,χ_sum]
      rw [show (∑ i : I, w s*χ v z s i*mass v z s)=
          ∑ i : I, (w s*mass v z s)*χ v z s i by
          apply Finset.sum_congr rfl; intro i _; ring,← Finset.mul_sum,χ_sum]
      ring

private theorem D_diag (v : Tuple E) : (∑ i, D v i i)=recip v := by simp [D,recip]
private theorem D_all (v : Tuple E) : (∑ i, ∑ j, D v i j)=recip v := by
  unfold recip
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [D]
  · intro j _ h; simp [D,Ne.symm h]
  · simp

/-- Both trace identities of Lemma 10, using singleton versus pair cardinality. -/
theorem trace_inputs (v z : ZeroSum E) (w : K v z → ℝ)
    (hv : ∀ i, 0<‖v.val i‖)
    (hs : ∀ y : ZeroSum E, objFirst A v y=∑ s : K v z, w s*constraintFirst B v s.val y) :
    (∑ i, stressMatrix v z w i i)=2*lengthSum v.val-singleMass v z w-recip v.val ∧
    (∑ i, ∑ j, stressMatrix v z w i j)=4*lengthSum v.val-3*singleMass v z w-recip v.val := by
  have hF := C53KKT.sum_weights v z w hv hs
  have hd : (∑ s, w s*mass v z s)=2*(∑ s, w s)-singleMass v z w := by
    unfold singleMass
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _; ring
  have ha : (∑ s, w s*(mass v z s)^2)=4*(∑ s, w s)-3*singleMass v z w := by
    unfold singleMass
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rcases mass_cases v z s with h|h <;> rw [h] <;> ring
  constructor
  · unfold stressMatrix
    rw [Finset.sum_sub_distrib,Q_diag,D_diag,hd,hF]
  · unfold stressMatrix
    simp only [Finset.sum_sub_distrib]
    rw [Q_all,D_all,ha,hF]

theorem singleMass_nonneg (v z : ZeroSum E) (w : K v z → ℝ) (hw : ∀ s, 0≤w s) :
    0≤singleMass v z w := by
  apply Finset.sum_nonneg
  intro s _
  apply mul_nonneg (hw s)
  rcases mass_cases v z s with h|h <;> rw [h] <;> norm_num

/-- The two Cauchy–Schwarz bounds used to give the stress its strict sign. -/
theorem length_bounds (v : Tuple E) (hz : total v=0) (hp : ∀ i, 0<‖v i‖) :
    0<lengthSum v ∧ 25≤lengthSum v*recip v ∧
      (lengthSum v)^2≤5*(10-C53Slack.T v)/3 := by
  have hF : 0<lengthSum v := by
    unfold lengthSum
    exact Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  refine ⟨hF,?_,?_⟩
  · have hh := Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset I)
      (fun _ => (1:ℝ)) (g := fun i => ‖v i‖) (fun i _ => hp i)
    have he : (25:ℝ)/lengthSum v≤recip v := by
      norm_num [lengthSum,recip,Finset.sum_const,nsmul_eq_mul] at hh ⊢
      <;> exact hh
    have hh' := (div_le_iff₀ hF).mp he
    linarith only [hh']
  · have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
      (fun _ => (1:ℝ)) (fun i => ‖v i‖)
    have he : (lengthSum v)^2≤5*C53Slack.Xsum v := by
      norm_num [lengthSum,C53Slack.Xsum,C53Slack.x,Finset.sum_const,nsmul_eq_mul] at hh ⊢
      <;> exact hh
    rw [(C53Slack.slack_identities v hz).1] at he
    linarith only [he]

/-- Columns of the Euclidean coordinate matrix are the actual five vectors. -/
def coordMatrix (v : Tuple E3) : V3 := fun k i => (v i) k

theorem coord_force (v : Tuple E3) (S : M) (j : I) (k : Fin 3) :
    (force v S j) k=∑ i, coordMatrix v k i*S i j := by
  change (EuclideanSpace.projₗ k) (∑ i, S i j • v i)=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change S i j*(v i) k=_
  unfold coordMatrix
  ring

theorem coord_zero_sum (v : ZeroSum E3) (k : Fin 3) : ∑ i, coordMatrix v.val k i=0 := by
  have h := congrArg (EuclideanSpace.projₗ k) (show total v.val=0 from v.property)
  change (EuclideanSpace.projₗ k) (∑ i, v.val i)=_ at h
  rw [map_sum,map_zero] at h
  exact h

theorem coord_kernel (v : Tuple E3) (l : I → ℝ) (h : coordMatrix v *ᵥ l=0) :
    (∑ i, l i • v i)=0 := by
  ext k
  change (EuclideanSpace.projₗ k) (∑ i, l i • v i)=0
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  have hh := congrFun h k
  change (∑ i, coordMatrix v k i*l i)=0 at hh
  simpa [coordMatrix,mul_comm] using hh

/-- Actual KKT multipliers now imply the signed rank-one formula, rather
than assuming that formula or the strict slack and trace inequalities.
The centered kernel structure and positive lengths are the remaining inputs. -/
theorem actual_signed_stress (v z : ZeroSum E3) (w : K v z → ℝ) (l : I → ℝ)
    (hv : v.val∈zeroBody) (hp : ∀ i, 0<‖v.val i‖)
    (hker : KernelSpan (coordMatrix v.val) l) (hl : ∑ i, l i=0)
    (hn : ∑ i, l i*l i=1) (hkl : coordMatrix v.val *ᵥ l=0)
    (hw : ∀ s, 0≤w s)
    (hs : ∀ y : ZeroSum E3, objFirst A v y=∑ s : K v z, w s*constraintFirst B v s.val y) :
    ∃ τ : ℝ, 0<τ ∧ ∃ η : I → ℝ, ∀ i j,
      Q (χ v z) w i j-D v.val i j=η i+η j-τ*l i*l j := by
  obtain ⟨hdiag,hall⟩ := trace_inputs v z w hp hs
  obtain ⟨hF,hR,hbound⟩ := length_bounds v.val hv.1 hp
  have hnorm : (∑ i : I, (l i)^2)=1 := by simpa [pow_two] using hn
  have hT := C53SlackStrict.actual_strict_slack v.val l hv hp hl
    (by rw [hnorm]; norm_num) (coord_kernel v.val l hkl)
  have hstat : ∀ k j t,
      (∑ i, coordMatrix v.val k i*stressMatrix v z w i j)=
      ∑ i, coordMatrix v.val k i*stressMatrix v z w i t := by
    intro k j t
    rw [← coord_force,← coord_force,constant_force v z w hs j t]
  exact signed_decomposition (coordMatrix v.val) (stressMatrix v z w) l
    (lengthSum v.val) (C53Slack.T v.val) (singleMass v z w) (recip v.val)
    hker hl hn (matrix_symm v z w) (coord_zero_sum v) hstat hdiag hall hF hT
    (singleMass_nonneg v z w hw) hR hbound

/-- The stress hypothesis of the previous stage's second-order test is
now supplied automatically, for every critical multiplier system. -/
theorem actual_weighted_tangent_zero (v z : ZeroSum E3) (l : I → ℝ)
    (hmax : C53.maximizes lengthSum zeroBody v.val)
    (hp : ∀ i, 0<‖v.val i‖)
    (hker : KernelSpan (coordMatrix v.val) l) (hl : ∑ i, l i=0)
    (hn : ∑ i, l i*l i=1) (hkl : coordMatrix v.val *ᵥ l=0)
    (hdiag : ∀ i, inner ℝ (v.val i) (z.val i)=0)
    (hc : ∀ s : ConstraintIndex, ‖B s v‖^2=1 → constraintFirst B v s z≤0) :
    (∑ i, l i • z.val i)=0 := by
  apply C53KKTGram.weighted_tangent_zero v z l hmax hp hdiag hc
  intro w hw hs
  exact actual_signed_stress v z w l hmax.1 hp hker hl hn hkl hw hs

#print axioms constant_force
#print axioms trace_inputs
#print axioms length_bounds
#print axioms actual_signed_stress
#print axioms actual_weighted_tangent_zero
end C53StressInputs
