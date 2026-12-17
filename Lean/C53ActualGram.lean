import C53StressInputs
import C53GramBridge

/-! Lemma 11 as a test on a genuine zero-sum maximizer. The positive-length,
rank and normalized-kernel hypotheses are explicit; all stress and tangent
conditions are derived below. Universal vanishing of the relevant active
pair multipliers is precisely the support condition of the paper. -/
open scoped BigOperators Matrix
noncomputable section
namespace C53ActualGram
open C53Reduction C53Existence C53SecondOrder C53KKT C53KKTGram
open C53RankBridge C53StressInputs

def rowsZero (Δ : M) : Prop := Δ *ᵥ ones=0

theorem row_sum_zero (Δ : M) (h : rowsZero Δ) (i : I) : ∑ j, Δ i j=0 := by
  have hh := congrFun h i
  simpa [Matrix.mulVec,dotProduct,ones] using hh

theorem col_sum_zero (Δ : M) (h : rowsZero Δ) (hs : Δᵀ=Δ) (j : I) : ∑ i, Δ i j=0 := by
  calc
    _ = ∑ i, Δ j i := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun B : M => B j i) hs
    _ = 0 := row_sum_zero Δ h j

/-- The scalar kernel block vanishes as a consequence of the stress
support condition and the actual signed stress, not as a tangent assumption. -/
theorem scalar_block_zero (Δ : M) (l η : I → ℝ) (τ : ℝ)
    (hΔ : Δᵀ=Δ) (hrow : rowsZero Δ) (hτ : 0<τ)
    (htrace : ∑ i, ∑ j, (η i+η j-τ*l i*l j)*Δ i j=0) :
    ∑ i, l i*(Δ *ᵥ l) i=0 := by
  have hleft : (∑ i : I, ∑ j : I, η i*Δ i j)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.mul_sum,row_sum_zero Δ hrow i,mul_zero]
  have hright : (∑ i : I, ∑ j : I, η j*Δ i j)=0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.mul_sum,col_sum_zero Δ hrow hΔ j,mul_zero]
  have hprod : (∑ i : I, ∑ j : I, τ*l i*l j*Δ i j)=
      τ*(∑ i, l i*(Δ *ᵥ l) i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring
  simp only [sub_mul,add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib] at htrace
  rw [hleft,hright,hprod] at htrace
  have hzero : τ*(∑ i, l i*(Δ *ᵥ l) i)=0 := by linarith only [htrace]
  exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hτ)

/-- Construct actual Euclidean vectors from the columns of a matrix. -/
def fromMatrix (Z : V3) : Tuple E3 := fun i => WithLp.toLp 2 (fun k => Z k i)

@[simp] theorem coord_fromMatrix (Z : V3) : coordMatrix (fromMatrix Z)=Z := by
  ext k i; rfl

private theorem fromMatrix_zero_sum (Z : V3) (h : Z *ᵥ ones=0) : total (fromMatrix Z)=0 := by
  ext k
  change (EuclideanSpace.projₗ k) (∑ i, fromMatrix Z i)=0
  rw [map_sum]
  have hh := congrFun h k
  simpa [Matrix.mulVec,dotProduct,ones,fromMatrix] using hh

theorem matrix_zero_sum (v : ZeroSum E3) : coordMatrix v.val *ᵥ ones=0 := by
  funext k
  simpa [Matrix.mulVec,dotProduct,ones] using coord_zero_sum v k

/-- Identify the coordinate Gram derivative with the intrinsic inner product. -/
theorem gram_entry (v z : Tuple E3) (i j : I) :
    ((coordMatrix v)ᵀ*coordMatrix z+(coordMatrix z)ᵀ*coordMatrix v) i j=
      inner ℝ (v i) (z j)+inner ℝ (z i) (v j) := by
  simp [Matrix.mul_apply,Matrix.transpose_apply,coordMatrix,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]

/-- The exact support restriction of Lemma 11, stated using the actual
first-order multiplier systems (critical set for the zero tangent). -/
def UniversalZero (v : ZeroSum E3) (Δ : M) : Prop :=
  ∀ w : K v 0 → ℝ, (∀ s, 0≤w s) →
    (∀ y : ZeroSum E3, objFirst A v y=∑ s : K v 0, w s*constraintFirst B v s.val y) →
    ∀ i j, i≠j → Δ i j≠0 → Q (χ v 0) w i j=0

/-- An inactive pair automatically has zero coefficient for any of the
actual critical multiplier systems, by complementarity. -/
theorem inactive_Q_zero (v z : ZeroSum E3) (w : K v z → ℝ) (i j : I)
    (hij : i≠j) (hinactive : ‖v.val i+v.val j‖^2≠1) : Q (χ v z) w i j=0 := by
  classical
  unfold Q
  apply Finset.sum_eq_zero
  intro s _
  by_cases hi : i∈s.val.val
  · by_cases hj : j∈s.val.val
    · exfalso
      have hsub : ({i,j} : Finset I) ⊆ s.val.val := by
        intro a ha
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with rfl|rfl <;> assumption
      have hc : ({i,j} : Finset I).card=2 := by simp [hij]
      have hcard : s.val.val.card≤2 := by rcases s.val.property with h|h <;> omega
      have he : ({i,j} : Finset I)=s.val.val :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      apply hinactive
      have h := s.property.1
      change ‖subsetSum v.val s.val.val‖^2=1 at h
      rw [← he] at h
      simpa [subsetSum,hij] using h
    · simp [χ,incidence,hj]
  · simp [χ,incidence,hi]

/-- Realize Δ as a feasible first-order direction and invoke the actual
second-order KKT inequality. This removes the curvature and Gram-kernel
block premises of the stage-5 bridge. -/
theorem gram_variation_test (v : ZeroSum E3) (l : I → ℝ) (Δ : M)
    (hmax : C53.maximizes lengthSum zeroBody v.val)
    (hp : ∀ i, 0<‖v.val i‖)
    (hsur : Function.Surjective (coordMatrix v.val).mulVec)
    (hker : KernelSpan (coordMatrix v.val) l)
    (hl : ∑ i, l i=0) (hn : ∑ i, l i*l i=1)
    (hkl : coordMatrix v.val *ᵥ l=0)
    (hΔ : Δᵀ=Δ) (hr : rowsZero Δ) (hd : ∀ i, Δ i i=0)
    (ha : ∀ i j, i≠j → ‖v.val i+v.val j‖^2=1 → Δ i j≤0)
    (hu : UniversalZero v Δ) : Δ *ᵥ l=0 := by
  obtain ⟨w,hw,hs⟩ := c53_first_order v hmax hp
  obtain ⟨τ,hτ,η,hη⟩ := actual_signed_stress v 0 w l hmax.1 hp hker hl hn hkl hw hs
  have ht : ∑ i, ∑ j, (η i+η j-τ*l i*l j)*Δ i j=0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : i=j
    · subst j; rw [hd i,mul_zero]
    · by_cases hne : Δ i j=0
      · rw [hne,mul_zero]
      · have hq := hu w hw hs i j hij hne
        have h := hη i j
        rw [hq] at h
        have he : η i+η j-τ*l i*l j=0 := by simpa [D,hij] using h.symm
        rw [he,zero_mul]
  have hblock := scalar_block_zero Δ l η τ hΔ hr hτ ht
  obtain ⟨Z,hZ,hz⟩ := C53GramBridge.realize_zero_sum (coordMatrix v.val) Δ l hsur hker hl hn
    (matrix_zero_sum v) hΔ hr hblock
  let z : ZeroSum E3 := ⟨fromMatrix Z,fromMatrix_zero_sum Z hz⟩
  have hentry (i j : I) : inner ℝ (v.val i) (z.val j)+inner ℝ (z.val i) (v.val j)=Δ i j := by
    rw [← gram_entry]
    change ((coordMatrix v.val)ᵀ*coordMatrix (fromMatrix Z)+(coordMatrix (fromMatrix Z))ᵀ*coordMatrix v.val) i j=_
    rw [coord_fromMatrix,hZ]
  have hdiag : ∀ i, inner ℝ (v.val i) (z.val i)=0 := by
    intro i
    have h := hentry i i
    rw [hd i,real_inner_comm (v.val i) (z.val i)] at h
    linarith
  have hc : ∀ s : ConstraintIndex, ‖B s v‖^2=1 → constraintFirst B v s z≤0 := by
    classical
    intro s h
    change inner ℝ (subsetSum v.val s.val) (subsetSum z.val s.val)≤0
    change ‖subsetSum v.val s.val‖^2=1 at h
    rcases s.property with hs'|hs'
    · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hs'
      rw [hi]
      simp [subsetSum,hdiag]
    · obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp hs'
      rw [he] at h ⊢
      have hactive : ‖v.val i+v.val j‖^2=1 := by simpa [subsetSum,hij] using h
      have hp' := ha i j hij hactive
      have h' := hentry i j
      simp [subsetSum,hij,inner_add_left,inner_add_right,hdiag]
      rw [real_inner_comm (z.val i) (v.val j)]
      linarith only [hp',h']
  have hzl := actual_weighted_tangent_zero v z l hmax hp hker hl hn hkl hdiag hc
  have hfinal := C53StressEnergy.gram_kernel v.val z.val l (coord_kernel v.val l hkl) hzl
  funext i
  change ∑ j, Δ i j*l j=0
  simpa only [hentry] using hfinal i

/-- In particular, a variation supported entirely on inactive edges has
no nonzero active derivatives or nonzero weighted coefficients. -/
theorem inactive_variation_test (v : ZeroSum E3) (l : I → ℝ) (Δ : M)
    (hmax : C53.maximizes lengthSum zeroBody v.val)
    (hp : ∀ i, 0<‖v.val i‖)
    (hsur : Function.Surjective (coordMatrix v.val).mulVec)
    (hker : KernelSpan (coordMatrix v.val) l)
    (hl : ∑ i, l i=0) (hn : ∑ i, l i*l i=1)
    (hkl : coordMatrix v.val *ᵥ l=0)
    (hΔ : Δᵀ=Δ) (hr : rowsZero Δ) (hd : ∀ i, Δ i i=0)
    (hsupp : ∀ i j, i≠j → Δ i j≠0 → ‖v.val i+v.val j‖^2≠1) : Δ *ᵥ l=0 := by
  apply gram_variation_test v l Δ hmax hp hsur hker hl hn hkl hΔ hr hd
  · intro i j hij ha
    by_cases hz : Δ i j=0
    · rw [hz]
    · exact False.elim (hsupp i j hij hz ha)
  · intro w hw hs i j hij hz
    exact inactive_Q_zero v 0 w i j hij (hsupp i j hij hz)

#print axioms scalar_block_zero
#print axioms gram_variation_test
#print axioms inactive_variation_test
end C53ActualGram
