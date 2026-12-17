import C53Tangent
import C53Gram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Lemma 10: centering and rank-one stress from the linear stationarity
identity. The rank hypothesis is expressed as the actual kernel statement,
not as the desired stress conclusion. The conversion from KKT weights to
this stationarity identity and the rank/nondegeneracy lemma remain separate. -/
open scoped Matrix BigOperators
noncomputable section
namespace C53RankBridge

abbrev I := Fin 5
abbrev M := Matrix I I ℝ
abbrev V3 := Matrix (Fin 3) I ℝ

def ones : I → ℝ := fun _ => 1

def cent : M := 1 - (1/5 : ℝ) • Matrix.vecMulVec ones ones

def kernelBlock (l : I → ℝ) : M := (1/5 : ℝ) • Matrix.vecMulVec ones ones + Matrix.vecMulVec l l

def proj (l : I → ℝ) : M := 1 - kernelBlock l

def KernelSpan (V : V3) (l : I → ℝ) : Prop :=
  ∀ x : I → ℝ, V *ᵥ x = 0 → ∃ a b : ℝ, ∀ i, x i = a + b*l i

/-- A zero-sum vector in the two-dimensional kernel belongs to its
one-dimensional centered part. -/
theorem centered_kernel_line (V : V3) (l x : I → ℝ)
    (hker : KernelSpan V l) (hl : ∑ i, l i = 0)
    (hx : V *ᵥ x = 0) (hs : ∑ i, x i = 0) :
    ∃ b : ℝ, ∀ i, x i = b*l i := by
  obtain ⟨a,b,hab⟩ := hker x hx
  have hsum : (∑ i, x i) = 5*a := by
    simp only [hab, Finset.sum_add_distrib, ← Finset.mul_sum, hl, mul_zero, add_zero]
    norm_num [Finset.sum_const, nsmul_eq_mul]
  have ha : a=0 := by linarith
  exact ⟨b, by intro i; rw [hab,ha,zero_add]⟩

/-- Every column of the centered stationary matrix belongs to the kernel.
This version accepts the centered stationarity and column sums directly. -/
theorem rank_one_of_stationarity (V : V3) (A : M) (l : I → ℝ)
    (hker : KernelSpan V l) (hl : ∑ i, l i=0)
    (hn : ∃ i, l i≠0) (hA : Aᵀ=A)
    (hstat : V*A=0) (hcent : ∀ j, ∑ i, A i j=0) :
    ∃ κ : ℝ, ∀ i j, A i j=κ*l i*l j := by
  refine C53Tangent.symmetric_line A l ?_ hn ?_
  · intro i j
    have h := congrArg (fun B : M => B j i) hA
    change A i j = A j i at h
    exact h
  · intro j
    apply centered_kernel_line V l (fun i => A i j) hker hl _ (hcent j)
    funext k
    have h := congrArg (fun B : V3 => B k j) hstat
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

/-- Centering preserves symmetry and gives exactly the row-mean formula. -/
theorem centered_symm (A : M) (hA : ∀ i j, A i j=A j i) :
    (C53Tangent.centered A)ᵀ=C53Tangent.centered A := by
  ext i j
  change A j i-C53Tangent.rowMean A j-C53Tangent.rowMean A i+C53Tangent.allMean A = _
  rw [hA j i]
  unfold C53Tangent.centered
  ring

theorem centered_column_sum (A : M) (hA : ∀ i j, A i j=A j i) (j : I) :
    ∑ i, C53Tangent.centered A i j=0 := by
  have hcol : (∑ i, A i j)=5*C53Tangent.rowMean A j := by
    unfold C53Tangent.rowMean
    rw [show (∑ i, A i j)=(∑ i, A j i) by
      exact Finset.sum_congr rfl (fun i _ => hA i j)]
    ring
  unfold C53Tangent.centered
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcol]
  simp [Finset.sum_const, nsmul_eq_mul, C53Tangent.allMean]
  <;> ring

/-- If VA has constant columns (the ordinary zero-sum stationarity
condition), V times the double-centered matrix is zero. -/
theorem centered_stationarity (V : V3) (A : M)
    (hz : ∀ k, ∑ i, V k i=0)
    (hstat : ∀ k j, (∑ i, V k i*A i j)=(∑ i, V k i*C53Tangent.rowMean A i)) :
    V*C53Tangent.centered A=0 := by
  ext k j
  simp only [Matrix.mul_apply, Matrix.zero_apply, C53Tangent.centered, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hstat k j,hz k]
  ring

/-- Constant columns imply the row-mean version of stationarity, by
averaging over all five columns. -/
theorem stationarity_average (V : V3) (A : M)
    (h : ∀ k j t, (∑ i, V k i*A i j)=(∑ i, V k i*A i t)) :
    ∀ k j, (∑ i, V k i*A i j)=(∑ i, V k i*C53Tangent.rowMean A i) := by
  intro k j
  have he : (∑ i, V k i*C53Tangent.rowMean A i) =
      (∑ t, ∑ i, V k i*A i t)/5 := by
    calc
      (∑ i, V k i*C53Tangent.rowMean A i) =
          ∑ i : I, (∑ t : I, V k i*A i t)/5 := by
        apply Finset.sum_congr rfl
        intro i _
        change V k i * ((∑ t : I, A i t)/5) = _
        calc
          V k i * ((∑ t : I, A i t)/5) =
              (V k i * (∑ t : I, A i t))/5 := by ring
          _ = _ := by rw [Finset.mul_sum]
      _ = (∑ i : I, ∑ t : I, V k i*A i t)/5 := by rw [Finset.sum_div]
      _ = (∑ t : I, ∑ i : I, V k i*A i t)/5 := by rw [Finset.sum_comm]
  rw [he]
  rw [show (∑ t : I, ∑ i, V k i*A i t) = ∑ _t : I, (∑ i, V k i*A i j) by
    exact Finset.sum_congr rfl (fun t _ => (h k j t).symm)]
  norm_num [Finset.sum_const,nsmul_eq_mul] <;> ring

/-- The full algebraic rank-one decomposition of Q-D from stationarity,
with no decomposition assumption. -/
theorem decomposition_from_stationarity (V : V3) (A : M) (l : I → ℝ)
    (hker : KernelSpan V l) (hl : ∑ i, l i=0) (hn : ∃ i, l i≠0)
    (hA : ∀ i j, A i j=A j i) (hz : ∀ k, ∑ i, V k i=0)
    (hstat : ∀ k j t, (∑ i, V k i*A i j)=(∑ i, V k i*A i t)) :
    ∃ κ : ℝ, ∃ η : I → ℝ, ∀ i j, A i j=κ*l i*l j+η i+η j := by
  obtain ⟨κ,hκ⟩ := rank_one_of_stationarity V (C53Tangent.centered A) l hker hl hn
    (centered_symm A hA) (centered_stationarity V A hz (stationarity_average V A hstat))
    (centered_column_sum A hA)
  obtain ⟨η,hη⟩ := C53Tangent.centered_stress_decomposition A l κ hκ
  exact ⟨κ,η,hη⟩

/-- Trace of a centered symmetric rank-one stress.  The scalar F,W,R
are, respectively, total length, singleton multiplier sum, and reciprocal
length sum; the diagonal/total-sum formulas are checked at the call site. -/
theorem trace_coefficient (A : M) (l : I → ℝ) (κ F W R : ℝ)
    (hA : ∀ i j, A i j=A j i) (hn : ∑ i, l i*l i=1)
    (hdec : ∀ i j, C53Tangent.centered A i j=κ*l i*l j)
    (hdiag : ∑ i, A i i=2*F-W-R)
    (hall : ∑ i, ∑ j, A i j=4*F-3*W-R) :
    (5/6)*κ=F-W/3-2*R/3 := by
  have hs : (∑ i, C53Tangent.centered A i i)=κ := by
    simp_rw [hdec, mul_assoc, ← Finset.mul_sum,hn,mul_one]
  have hmean : (∑ i, C53Tangent.rowMean A i)=(4*F-3*W-R)/5 := by
    unfold C53Tangent.rowMean
    rw [← Finset.sum_div,hall]
  have hh : C53Tangent.allMean A=(4*F-3*W-R)/25 := by
    unfold C53Tangent.allMean
    rw [hmean]
    ring
  unfold C53Tangent.centered at hs
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
  rw [hdiag,hmean,hh] at hs
  norm_num [Finset.sum_const,nsmul_eq_mul] at hs
  linarith

/-- Signed rank-one decomposition including positivity of tau. All trace
inputs are numeric consequences of the multiplier sums in Lemma 10;
they remain explicit here rather than hidden in an axiom. -/
theorem signed_decomposition (V : V3) (A : M) (l : I → ℝ) (F T W R : ℝ)
    (hker : KernelSpan V l) (hl : ∑ i, l i=0) (hn : ∑ i, l i*l i=1)
    (hA : ∀ i j, A i j=A j i) (hz : ∀ k, ∑ i, V k i=0)
    (hstat : ∀ k j t, (∑ i, V k i*A i j)=(∑ i, V k i*A i t))
    (hdiag : ∑ i, A i i=2*F-W-R) (hall : ∑ i, ∑ j, A i j=4*F-3*W-R)
    (hF : 0<F) (hT : 1<T) (hW : 0≤W) (hR : 25≤F*R)
    (hbound : F^2≤5*(10-T)/3) :
    ∃ τ : ℝ, 0<τ ∧ ∃ η : I → ℝ, ∀ i j, A i j=η i+η j-τ*l i*l j := by
  have hnon : ∃ i, l i≠0 := by
    by_contra! h
    simp [h] at hn
  obtain ⟨κ,hκ⟩ := rank_one_of_stationarity V (C53Tangent.centered A) l hker hl hnon
    (centered_symm A hA) (centered_stationarity V A hz (stationarity_average V A hstat))
    (centered_column_sum A hA)
  have htr := trace_coefficient A l κ F W R hA hn hκ hdiag hall
  have hneg := C53Gram.stress_trace_neg F T W R κ hF hT hW hR hbound htr
  obtain ⟨η,hη⟩ := C53Tangent.centered_stress_decomposition A l κ hκ
  refine ⟨-κ,by linarith,η,?_⟩
  intro i j
  rw [hη i j]
  ring

#print axioms signed_decomposition
#print axioms decomposition_from_stationarity
#print axioms trace_coefficient
end C53RankBridge
