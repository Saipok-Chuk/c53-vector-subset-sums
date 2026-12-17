import C53Tangent
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Positivity

/-! The rank-one stress identity evaluated on a genuine zero-sum vector
tangent, and its second-order consequence. The rank-one stress itself
must first be derived from stationarity (not assumed at global maxima). -/
open scoped BigOperators
noncomputable section
namespace C53StressEnergy
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*} [Fintype ι]

def energy (A : ι → ι → ℝ) (z : ι → V) : ℝ :=
  ∑ i, ∑ j, A i j*inner ℝ (z i) (z j)

/-- The row and column potentials cancel on the zero-sum subspace. -/
theorem stress_energy (z : ι → V) (η l : ι → ℝ) (τ : ℝ)
    (hz : (∑ i, z i)=0) :
    energy (fun i j => η i+η j-τ*l i*l j) z = -τ*‖∑ i, l i • z i‖^2 := by
  have hrow : (∑ i, ∑ j, η i*inner ℝ (z i) (z j))=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.mul_sum,← inner_sum,hz,inner_zero_right,mul_zero]
  have hcol : (∑ i, ∑ j, η j*inner ℝ (z i) (z j))=0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.mul_sum,← sum_inner,hz,inner_zero_left,mul_zero]
  have hprod : (∑ i, ∑ j, τ*l i*l j*inner ℝ (z i) (z j))=τ*‖∑ i, l i • z i‖^2 := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_left,real_inner_smul_right]
    ring
  unfold energy
  simp only [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hrow,hcol,hprod]
  ring

/-- If the second-order test gives a nonpositive curvature, then the
actual weighted vector tangent is zero. -/
theorem force_kernel (z : ι → V) (η l : ι → ℝ) (τ : ℝ)
    (hz : (∑ i, z i)=0) (hτ : 0<τ)
    (hcurv : 0≤energy (fun i j => η i+η j-τ*l i*l j) z) :
    (∑ i, l i • z i)=0 := by
  rw [stress_energy z η l τ hz] at hcurv
  have h := C53Tangent.curvature_forces_zero τ (‖∑ i, l i • z i‖^2) hτ (sq_nonneg _) (by linarith)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

/-- This is the actual Gram tangent annihilation identity in inner-product
notation. It avoids coordinate matrices or a choice of basis. -/
theorem gram_kernel (v z : ι → V) (l : ι → ℝ)
    (hv : (∑ j, l j • v j)=0) (hz : (∑ j, l j • z j)=0) :
    ∀ i, (∑ j, (inner ℝ (v i) (z j)+inner ℝ (z i) (v j))*l j)=0 := by
  intro i
  calc
    _ = (∑ j, inner ℝ (v i) (l j • z j))+(∑ j, inner ℝ (z i) (l j • v j)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [real_inner_smul_right]
      ring
    _ = 0 := by rw [← inner_sum,← inner_sum,hv,hz,inner_zero_right,inner_zero_right]; norm_num

#print axioms stress_energy
#print axioms force_kernel
#print axioms gram_kernel
end C53StressEnergy
