import C53Reduction
import C53Scalar

/-! Lemma 9: exact slack identities for actual zero-sum vectors, and the
isolated/common vertex obstructions once the strict slack lower bound is
known. The positive-semidefinite Gram argument proving that lower bound
is not assumed as an axiom and is not yet implemented here. -/
open scoped BigOperators
noncomputable section
namespace C53Slack
open C53Reduction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def x (v : Tuple E) (i : Fin 5) : ℝ := ‖v i‖^2
def delta (v : Tuple E) (i j : Fin 5) : ℝ := 1 - ‖v i+v j‖^2
def degree (v : Tuple E) (i : Fin 5) : ℝ := ∑ j ∈ Finset.univ.erase i, delta v i j
def Xsum (v : Tuple E) : ℝ := ∑ i, x v i
/-- Half of the directed pair sum; symmetry counts each unordered pair once. -/
def T (v : Tuple E) : ℝ := (∑ i, degree v i)/2

theorem delta_symm (v : Tuple E) (i j : Fin 5) : delta v i j = delta v j i := by
  simp [delta, add_comm]

theorem pair_row_sum (v : Tuple E) (hz : total v = 0) (i : Fin 5) :
    (∑ j ∈ Finset.univ.erase i, ‖v i+v j‖^2) = x v i + Xsum v := by
  have hx := Finset.sum_erase_add (Finset.univ : Finset (Fin 5))
    (fun j => ‖v j‖^2) (Finset.mem_univ i)
  have hinner : (∑ j : Fin 5, inner ℝ (v i) (v j)) = 0 := by
    rw [← inner_sum, show (∑ j : Fin 5, v j) = 0 from hz, inner_zero_right]
  have hi := Finset.sum_erase_add (Finset.univ : Finset (Fin 5))
    (fun j => inner ℝ (v i) (v j)) (Finset.mem_univ i)
  rw [hinner, real_inner_self_eq_norm_sq] at hi
  simp only [Xsum, x]
  simp_rw [norm_add_sq_real]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcard : (Finset.univ.erase i).card = 4 := by simp
  norm_num [Finset.sum_const, hcard, nsmul_eq_mul] <;> linarith only [hx,hi,hinner]

theorem degree_identity (v : Tuple E) (hz : total v = 0) (i : Fin 5) :
    degree v i = 4 - x v i - Xsum v := by
  unfold degree delta
  rw [Finset.sum_sub_distrib, pair_row_sum v hz i]
  have hcard : (Finset.univ.erase i).card = 4 := by simp
  norm_num [Finset.sum_const, hcard, nsmul_eq_mul] <;> ring

theorem slack_identities (v : Tuple E) (hz : total v = 0) :
    Xsum v = (10-T v)/3 ∧ ∀ i, x v i = (2+T v)/3-degree v i := by
  have hsum : (∑ i : Fin 5, degree v i) = 20-6*Xsum v := by
    calc
      (∑ i : Fin 5, degree v i) = ∑ i : Fin 5, (4 - x v i - Xsum v) :=
        Finset.sum_congr rfl (fun i _ => degree_identity v hz i)
      _ = 20-6*Xsum v := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        change (∑ _ : Fin 5, (4:ℝ)) - Xsum v - (∑ _ : Fin 5, Xsum v) = _
        norm_num [Finset.sum_const,nsmul_eq_mul] <;> ring
  have hT : T v = (20-6*Xsum v)/2 := by simp [T,hsum]
  constructor
  · linarith
  · intro i
    linarith only [hT,degree_identity v hz i]

theorem no_zero_degree (v : Tuple E) (hv : v ∈ zeroBody) (hT : 1 < T v)
    (i : Fin 5) : degree v i ≠ 0 := by
  have hx : x v i ≤ 1 := by
    unfold x
    have h := hv.2.1 i
    have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+‖v i‖ by linarith [norm_nonneg (v i)])
    nlinarith only [hp]
  have hi := (slack_identities v hv.1).2 i
  intro hn
  linarith

theorem no_common_vertex (v : Tuple E) (hz : total v = 0) (hT : 1 < T v)
    (i : Fin 5) : degree v i ≠ T v := by
  have hx : 0 ≤ x v i := sq_nonneg _
  have hi := (slack_identities v hz).2 i
  intro hn
  linarith

#print axioms pair_row_sum
#print axioms slack_identities
#print axioms no_zero_degree
#print axioms no_common_vertex

end C53Slack
