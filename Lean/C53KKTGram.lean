import C53KKT
import C53StressEnergy
import C53RankBridge

/-! Connect the actual C53 second-order multiplier inequality to the
stress energy of Q-D. The remaining input is the signed rank-one stress
for each multiplier system, which must be obtained from Lemma 10 and
rank/nondegeneracy. This theorem does not assume the curvature inequality
or the vanishing of the weighted tangent. -/
open scoped BigOperators
noncomputable section
namespace C53KKTGram
open C53Reduction C53SecondOrder C53StressEnergy

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Type*} [Fintype κ]

def incidence (s : Finset (Fin 5)) (i : Fin 5) : ℝ := if i∈s then 1 else 0

theorem incidence_sum (s : Finset (Fin 5)) (z : Tuple V) :
    (∑ i, incidence s i • z i)=subsetSum z s := by
  unfold subsetSum
  symm
  calc
    (∑ i ∈ s, z i) = ∑ i ∈ s, incidence s i • z i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [incidence,hi]
    _ = ∑ i, incidence s i • z i := by
      apply Finset.sum_subset (Finset.subset_univ s)
      intro i _ hi
      simp [incidence,hi]

def Q (χ : κ → Fin 5 → ℝ) (w : κ → ℝ) (i j : Fin 5) : ℝ :=
  ∑ s, w s*χ s i*χ s j

def D (v : Tuple V) (i j : Fin 5) : ℝ := if i=j then 1/‖v i‖ else 0

theorem Q_symm (χ : κ → Fin 5 → ℝ) (w : κ → ℝ) (i j : Fin 5) :
    Q χ w i j=Q χ w j i := by
  unfold Q
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem Q_energy (χ : κ → Fin 5 → ℝ) (w : κ → ℝ) (z : Tuple V) :
    energy (Q χ w) z=∑ s, w s*‖∑ i, χ s i • z i‖^2 := by
  calc
    _ = ∑ i : Fin 5, ∑ j : Fin 5, ∑ s : κ,
        w s*χ s i*χ s j*inner ℝ (z i) (z j) := by
      unfold energy Q
      simp_rw [Finset.sum_mul]
    _ = ∑ i : Fin 5, ∑ s : κ, ∑ j : Fin 5,
        w s*χ s i*χ s j*inner ℝ (z i) (z j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ s : κ, ∑ i : Fin 5, ∑ j : Fin 5,
        w s*χ s i*χ s j*inner ℝ (z i) (z j) := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← real_inner_self_eq_norm_sq,sum_inner,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_smul_left,real_inner_smul_right]
      ring

theorem D_energy (v z : Tuple V) : energy (D v) z=∑ i, ‖z i‖^2/‖v i‖ := by
  unfold energy D
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [real_inner_self_eq_norm_sq,div_eq_mul_inv,mul_comm]
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

theorem energy_sub (A B : Fin 5 → Fin 5 → ℝ) (z : Tuple V) :
    energy (fun i j => A i j-B i j) z=energy A z-energy B z := by
  unfold energy
  simp only [sub_mul,Finset.sum_sub_distrib]

/-- Take the first and second variations at the actual zero-sum maximizer.
The only additional stress input is the universally valid formula for
all stationary multiplier systems at that point. -/
theorem weighted_tangent_zero (v z : C53KKT.ZeroSum V) (l : Fin 5 → ℝ)
    (hmax : C53.maximizes lengthSum zeroBody v.val)
    (hv : ∀ i, 0<‖v.val i‖)
    (hdiag : ∀ i, inner ℝ (v.val i) (z.val i)=0)
    (hc : ∀ s : C53KKT.ConstraintIndex, ‖C53KKT.B s v‖^2=1 →
      constraintFirst C53KKT.B v s z≤0)
    (hst : ∀ (w : Critical C53KKT.B v z → ℝ), (∀ s, 0≤w s) →
      (∀ y : C53KKT.ZeroSum V, objFirst C53KKT.A v y =
        ∑ s : Critical C53KKT.B v z, w s*constraintFirst C53KKT.B v s.val y) →
      ∃ τ : ℝ, 0<τ ∧ ∃ η : Fin 5 → ℝ, ∀ i j,
        Q (fun (s : Critical C53KKT.B v z) => incidence s.val.val) w i j-D v.val i j=
          η i+η j-τ*l i*l j) :
    (∑ i, l i • z.val i)=0 := by
  have hfirst : objFirst C53KKT.A v z=0 := by
    change (∑ i : Fin 5, inner ℝ (v.val i) (z.val i)/‖v.val i‖)=0
    simp [hdiag]
  obtain ⟨w,hw,hs,hsec⟩ := C53KKT.c53_second_order v z hmax hv hfirst hc
  let χ : Critical C53KKT.B v z → Fin 5 → ℝ := fun s => incidence s.val.val
  obtain ⟨τ,hτ,η,hη⟩ := hst w hw hs
  have hleft : objSecond C53KKT.A v z=energy (D v.val) z.val := by
    rw [D_energy]
    change (∑ i : Fin 5, (‖z.val i‖^2/‖v.val i‖-(inner ℝ (v.val i) (z.val i))^2/‖v.val i‖^3))=_
    simp [hdiag]
  have hright : (∑ s : Critical C53KKT.B v z, w s*‖C53KKT.B s.val z‖^2)=energy (Q χ w) z.val := by
    rw [Q_energy]
    apply Finset.sum_congr rfl
    intro s _
    rw [show (∑ i, χ s i • z.val i)=C53KKT.B s.val z by
      exact incidence_sum s.val.val z.val]
  rw [hleft,hright] at hsec
  have henergy : 0≤energy (fun i j => η i+η j-τ*l i*l j) z.val := by
    have he : (fun i j => Q χ w i j-D v.val i j)=(fun i j => η i+η j-τ*l i*l j) := by
      funext i j
      exact hη i j
    rw [← he,energy_sub]
    linarith only [hsec]
  exact force_kernel z.val η l τ z.property hτ henergy

/-- Once a genuine feasible Gram tangent has been realized, the
second-order KKT test annihilates its kernel direction. -/
theorem actual_gram_annihilation (v z : Tuple V) (l : Fin 5 → ℝ)
    (hv : (∑ i, l i • v i)=0) (hz : (∑ i, l i • z i)=0) :
    ∀ i, (∑ j, (inner ℝ (v i) (z j)+inner ℝ (z i) (v j))*l j)=0 :=
  gram_kernel v z l hv hz

#print axioms Q_energy
#print axioms D_energy
#print axioms weighted_tangent_zero
end C53KKTGram
