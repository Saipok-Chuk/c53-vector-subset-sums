import C53RankBridge
import C53StressEnergy

/-! The linear-algebra part of Lemma 11, using surjectivity rather than
an assumed right inverse or an assumed projector. The remaining analytic
input is explicitly the second-order inequality for a realized tangent. -/
open scoped Matrix BigOperators
noncomputable section
namespace C53GramBridge
set_option maxHeartbeats 4000000
open C53RankBridge

abbrev R3 := Matrix I (Fin 3) ℝ

/-- Choose preimages of the three standard basis vectors. -/
theorem right_inverse (V : V3) (hsur : Function.Surjective V.mulVec) :
    ∃ R : R3, V*R=1 := by
  choose x hx using fun j : Fin 3 => hsur (Pi.single j (1:ℝ))
  let R : R3 := fun i j => x j i
  refine ⟨R,?_⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.mulVec_single_one]
  exact hx j

private theorem kernel_action (l x : I → ℝ) (i : I) :
    (kernelBlock l *ᵥ x) i=(∑ j, x j)/5+l i*(∑ j, l j*x j) := by
  simp only [kernelBlock, Matrix.mulVec, dotProduct, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, ones, one_mul,
    mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

private theorem proj_action (l x : I → ℝ) (i : I) :
    (proj l *ᵥ x) i=x i-(∑ j, x j)/5-l i*(∑ j, l j*x j) := by
  unfold proj
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  change x i-(kernelBlock l *ᵥ x) i=_
  rw [kernel_action]
  ring

private theorem proj_symm (l : I → ℝ) : (proj l)ᵀ=proj l := by
  unfold proj kernelBlock
  simp [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_vecMulVec]

/-- P annihilates the actual kernel, using its spanning property. -/
theorem proj_kills_kernel (V : V3) (l x : I → ℝ)
    (hker : KernelSpan V l) (hzero : ∑ j, l j=0) (hunit : ∑ j, l j*l j=1)
    (hx : V *ᵥ x=0) : proj l *ᵥ x=0 := by
  obtain ⟨a,b,hab⟩ := hker x hx
  have h1 : (∑ j, x j)=5*a := by
    simp only [hab,Finset.sum_add_distrib,← Finset.mul_sum,hzero,mul_zero,add_zero]
    norm_num [Finset.sum_const,nsmul_eq_mul]
  have h2 : (∑ j, l j*x j)=b := by
    calc
      _ = ∑ j, (a*l j+b*(l j*l j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hab]
        ring
      _ = b := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hzero,hunit]; ring
  funext i
  rw [proj_action,h1,h2,hab]
  simp
  <;> ring

/-- Starting with a surjective V, correct the arbitrary right inverse
by the explicit orthogonal projector onto the kernel complement. -/
theorem symmetric_right_inverse (V : V3) (l : I → ℝ)
    (hsur : Function.Surjective V.mulVec) (hker : KernelSpan V l)
    (hzero : ∑ j, l j=0) (hunit : ∑ j, l j*l j=1) :
    ∃ R : R3, R*V=proj l := by
  obtain ⟨R0,hR0⟩ := right_inverse V hsur
  have hkerM : V*(R0*V-1)=0 := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,hR0]
    simp only [Matrix.one_mul,Matrix.mul_one,sub_self]
  have hkill : proj l*(R0*V-1)=0 := by
    ext i j
    have hx : V *ᵥ (R0*V-1).col j=0 := by
      rw [← Matrix.col_mul_eq_mulVec_col,hkerM]
      rfl
    have hy := proj_kills_kernel V l ((R0*V-1).col j) hker hzero hunit hx
    have hz := congrFun hy i
    simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.col] using hz
  refine ⟨proj l*R0,?_⟩
  rw [Matrix.mul_sub,Matrix.mul_one] at hkill
  rw [Matrix.mul_assoc]
  exact sub_eq_zero.mp hkill

/-- Derive the vanishing of the kernel block of Delta from just its row
sums and the scalar condition lambda^T Delta lambda=0. -/
theorem kernel_block_zero (Δ : M) (l : I → ℝ) (hΔ : Δᵀ=Δ)
    (h1 : Δ *ᵥ ones=0) (hll : ∑ i, l i*(Δ *ᵥ l) i=0) :
    kernelBlock l*Δ*kernelBlock l=0 := by
  have hs : (∑ i, (Δ *ᵥ l) i)=0 := by
    have hcol : ∀ j, (∑ i, Δ i j)=0 := by
      intro j
      have hj := congrFun h1 j
      have he : (∑ i, Δ i j)=(∑ i, Δ j i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun A : M => A j i) hΔ
      rw [he]
      simpa [Matrix.mulVec,dotProduct,ones] using hj
    simp only [Matrix.mulVec,dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,hcol,zero_mul]
    simp
  have hk : kernelBlock l *ᵥ (Δ *ᵥ l)=0 := by
    funext i
    rw [kernel_action,hs,hll]
    simp
  have hx (x : I → ℝ) : kernelBlock l *ᵥ x = ((∑ j, x j)/5) • ones + (∑ j, l j*x j) • l := by
    funext i
    rw [kernel_action]
    simp [ones,mul_comm]
  apply Matrix.mulVec_injective
  funext x
  rw [Matrix.zero_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hx x,
    Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,h1,smul_zero,zero_add,
    Matrix.mulVec_smul,hk,smul_zero]

/-- The Gram tangent exists and is itself zero-sum. No right inverse or
projector hypothesis remains: both have been constructed above. -/
theorem realize_zero_sum (V : V3) (Δ : M) (l : I → ℝ)
    (hsur : Function.Surjective V.mulVec) (hker : KernelSpan V l)
    (hl0 : ∑ j, l j=0) (hl1 : ∑ j, l j*l j=1)
    (hV : V *ᵥ ones=0) (hΔ : Δᵀ=Δ)
    (h1 : Δ *ᵥ ones=0) (hll : ∑ i, l i*(Δ *ᵥ l) i=0) :
    ∃ Z : V3, Vᵀ*Z+Zᵀ*V=Δ ∧ Z *ᵥ ones=0 := by
  obtain ⟨R,hR⟩ := symmetric_right_inverse V l hsur hker hl0 hl1
  have hsym : (R*V)ᵀ=R*V := by rw [hR]; exact proj_symm l
  have hblock : (1-R*V)*Δ*(1-R*V)=0 := by
    rw [hR,show 1-proj l=kernelBlock l by unfold proj; abel]
    exact kernel_block_zero Δ l hΔ h1 hll
  obtain ⟨Z,hZ⟩ := C53Tangent.realize_gram_tangent V R Δ hsym hΔ hblock
  have hzero : Vᵀ *ᵥ (Z *ᵥ ones)=0 := by
    have he := congrArg (fun A : M => A *ᵥ ones) hZ
    rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hV,Matrix.mulVec_zero,add_zero,h1] at he
    exact he
  obtain ⟨R0,hR0⟩ := right_inverse V hsur
  have ht : R0ᵀ*Vᵀ=1 := by rw [← Matrix.transpose_mul,hR0]; simp
  have hh := congrArg (fun x : I → ℝ => R0ᵀ *ᵥ x) hzero
  rw [Matrix.mulVec_mulVec,ht,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
  exact ⟨Z,hZ,hh⟩

/-- Last step in matrix coordinates, when the curvature inequality has
been supplied by the KKT calculation. The sum of coordinate squares is
not an extra hypothesis about the tangent. -/
theorem gram_annihilation_from_curvature (V Z : V3) (Δ : M) (l : I → ℝ) (τ : ℝ)
    (hΔ : Vᵀ*Z+Zᵀ*V=Δ) (hV : V *ᵥ l=0) (hτ : 0<τ)
    (hcurv : τ*(∑ k, ((Z *ᵥ l) k)^2)≤0) : Δ *ᵥ l=0 := by
  have hn : 0≤∑ k, ((Z *ᵥ l) k)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he := C53Tangent.curvature_forces_zero τ _ hτ hn hcurv
  have hz : Z *ᵥ l=0 := by
    funext k
    have hh : ((Z *ᵥ l) k)^2 ≤ ∑ j, ((Z *ᵥ l) j)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ k)
    rw [he] at hh
    have hq : ((Z *ᵥ l) k)^2=0 := le_antisymm hh (sq_nonneg _)
    exact sq_eq_zero_iff.mp hq
  exact C53Tangent.tangent_annihilates V Z Δ l hΔ hV hz

#print axioms right_inverse
#print axioms realize_zero_sum
#print axioms gram_annihilation_from_curvature
end C53GramBridge
