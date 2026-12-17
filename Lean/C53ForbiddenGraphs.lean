import C53ActualGram
import C53Stress
import Mathlib.Tactic.FinCases

/-! Connect the inactive Gram-variation test to the labeled forbidden
configurations of Lemma 12. The rank/nonparallel hypotheses are still
explicit; relabeling these theorems and connecting the mask enumeration
are separate from the three exclusions below. -/
open scoped BigOperators Matrix
noncomputable section
namespace C53ForbiddenGraphs
open C53Reduction C53Existence C53KKT C53KKTGram
open C53RankBridge C53StressInputs C53ActualGram

def NoTriple (l : I → ℝ) : Prop := ∀ i j k, i≠j → j≠k → i≠k → ¬(l i=l j ∧ l j=l k)

def inactive (v : ZeroSum E3) (i j : I) : Prop := ‖v.val i+v.val j‖^2≠1

/-- No-three-equal follows from pairwise linear independence, the zero sum
and the nonzero centered kernel relation. -/
theorem noTriple_of_independent (v : Tuple E3) (l : I → ℝ)
    (hzero : total v=0) (hl : ∑ i, l i=0) (hn : ∑ i, l i*l i=1)
    (hk : (∑ i, l i • v i)=0)
    (hind : ∀ i j, i≠j → ∀ a b : ℝ, a • v i+b • v j=0 → a=0 ∧ b=0) : NoTriple l := by
  classical
  intro i j k hij hjk hik hsame
  let s : Finset I := {i,j,k}
  let f : I → E3 := fun t => (l t-l i) • v t
  have hf : (∑ t, f t)=0 := by
    simp only [f,sub_smul,Finset.sum_sub_distrib,← Finset.smul_sum,hk,
      show (∑ t, v t)=0 from hzero,smul_zero,sub_zero]
  have hs : ∀ t∈s, l t=l i := by
    intro t ht
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · rfl
    · exact hsame.1.symm
    · exact (hsame.1.trans hsame.2).symm
  have hs0 : ∑ t∈s, f t=0 := by
    apply Finset.sum_eq_zero
    intro t ht
    simp [f,hs t ht]
  have hcard : s.card=3 := by simp [s,hij,hjk,hik]
  have hcc : sᶜ.card=2 := by simp [Finset.card_compl,hcard]
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hcc
  have hsum := Finset.sum_compl_add_sum s f
  rw [hf,hs0,add_zero,he] at hsum
  have hab0 : (l a-l i) • v a+(l b-l i) • v b=0 := by simpa [f,hab] using hsum
  obtain ⟨ha,hb⟩ := hind a b hab _ _ hab0
  have hall : ∀ t, l t=l i := by
    intro t
    by_cases ht : t∈s
    · exact hs t ht
    · have ht' : t∈({a,b}:Finset I) := by rw [← he]; simpa using ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht'
      rcases ht' with rfl|rfl <;> linarith only [ha,hb]
  have hz : l i=0 := by
    norm_num [hall,Finset.sum_const,nsmul_eq_mul] at hl
    <;> linarith
  simp [hall,hz] at hn

/-- Package the genuine KKT/stress consequences for the graph proof. -/
theorem normalized_pair_stress (v : ZeroSum E3) (l : I → ℝ)
    (hm : C53.maximizes lengthSum zeroBody v.val) (hp : ∀ i, 0<‖v.val i‖)
    (hker : KernelSpan (coordMatrix v.val) l) (hl : ∑ i, l i=0)
    (hn : ∑ i, l i*l i=1) (hkl : coordMatrix v.val *ᵥ l=0) :
    ∃ e : I → ℝ, (∀ i j, i≠j → 0≤e i+e j-l i*l j) ∧
      ∀ i j, i≠j → inactive v i j → e i+e j=l i*l j := by
  classical
  obtain ⟨w,hw,hs⟩ := c53_first_order v hm hp
  obtain ⟨τ,hτ,η,hη⟩ := actual_signed_stress v 0 w l hm.1 hp hker hl hn hkl hw hs
  let e : I → ℝ := fun i => η i/τ
  have he (i j : I) (hij : i≠j) : e i+e j-l i*l j=Q (χ v 0) w i j/τ := by
    have hQ : Q (χ v 0) w i j=η i+η j-τ*l i*l j := by simpa [D,hij] using hη i j
    rw [hQ]
    dsimp [e]
    field_simp [ne_of_gt hτ] <;> ring
  refine ⟨e,?_,?_⟩
  · intro i j hij
    rw [he i j hij]
    apply div_nonneg _ hτ.le
    unfold Q
    apply Finset.sum_nonneg
    intro s _
    have ha : 0≤χ v 0 s i := by by_cases h : i∈s.val.val <;> simp [χ,incidence,h]
    have hb : 0≤χ v 0 s j := by by_cases h : j∈s.val.val <;> simp [χ,incidence,h]
    exact mul_nonneg (mul_nonneg (hw s) ha) hb
  · intro i j hij hi
    have h := he i j hij
    rw [inactive_Q_zero v 0 w i j hij hi,zero_div] at h
    linarith

private def squareVar : M := fun i j =>
  if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) then 1
  else if (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨ (i=0 ∧ j=3) ∨ (i=3 ∧ j=0) then -1 else 0
private theorem square_sym : squareVarᵀ=squareVar := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [squareVar,Matrix.transpose_apply]
private theorem square_diag : ∀ i, squareVar i i=0 := by
  intro i; fin_cases i <;> norm_num [squareVar]
private theorem square_rows : rowsZero squareVar := by
  change squareVar *ᵥ ones=0
  funext i
  simp only [Matrix.mulVec,dotProduct,ones,mul_one,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Pi.zero_apply]
  fin_cases i
  · change squareVar 0 0 + (squareVar 0 1 + (squareVar 0 2 + (squareVar 0 3 + (squareVar 0 4)))) = 0
    norm_num [squareVar]
  · change squareVar 1 0 + (squareVar 1 1 + (squareVar 1 2 + (squareVar 1 3 + (squareVar 1 4)))) = 0
    norm_num [squareVar]
  · change squareVar 2 0 + (squareVar 2 1 + (squareVar 2 2 + (squareVar 2 3 + (squareVar 2 4)))) = 0
    norm_num [squareVar]
  · change squareVar 3 0 + (squareVar 3 1 + (squareVar 3 2 + (squareVar 3 3 + (squareVar 3 4)))) = 0
    norm_num [squareVar]
  · change squareVar 4 0 + (squareVar 4 1 + (squareVar 4 2 + (squareVar 4 3 + (squareVar 4 4)))) = 0
    norm_num [squareVar]
private theorem square_support (v : ZeroSum E3) (h01 : inactive v 0 1) (h03 : inactive v 0 3) (h12 : inactive v 1 2) (h23 : inactive v 2 3) :
    ∀ i j, i≠j → squareVar i j≠0 → ‖v.val i+v.val j‖^2≠1 := by
  intro i j hij hd
  fin_cases i <;> fin_cases j
  · exfalso; norm_num [squareVar] at hd
  · exact h01
  · exfalso; norm_num [squareVar] at hd
  · exact h03
  · exfalso; norm_num [squareVar] at hd
  · change ‖v.val 1+v.val 0‖^2≠1
    rw [add_comm (v.val 1) (v.val 0)]
    exact h01
  · exfalso; norm_num [squareVar] at hd
  · exact h12
  · exfalso; norm_num [squareVar] at hd
  · exfalso; norm_num [squareVar] at hd
  · exfalso; norm_num [squareVar] at hd
  · change ‖v.val 2+v.val 1‖^2≠1
    rw [add_comm (v.val 2) (v.val 1)]
    exact h12
  · exfalso; norm_num [squareVar] at hd
  · exact h23
  · exfalso; norm_num [squareVar] at hd
  · change ‖v.val 3+v.val 0‖^2≠1
    rw [add_comm (v.val 3) (v.val 0)]
    exact h03
  · exfalso; norm_num [squareVar] at hd
  · change ‖v.val 3+v.val 2‖^2≠1
    rw [add_comm (v.val 3) (v.val 2)]
    exact h23
  · exfalso; norm_num [squareVar] at hd
  · exfalso; norm_num [squareVar] at hd
  · exfalso; norm_num [squareVar] at hd
  · exfalso; norm_num [squareVar] at hd
  · exfalso; norm_num [squareVar] at hd
  · exfalso; norm_num [squareVar] at hd
  · exfalso; norm_num [squareVar] at hd

/-- Exclude the labeled square configuration at the actual maximizer. -/
theorem square_impossible (v : ZeroSum E3) (l : I → ℝ)
    (hm : C53.maximizes lengthSum zeroBody v.val) (hp : ∀ i, 0<‖v.val i‖)
    (hsur : Function.Surjective (coordMatrix v.val).mulVec)
    (hker : KernelSpan (coordMatrix v.val) l) (hl : ∑ i, l i=0)
    (hn : ∑ i, l i*l i=1) (hkl : coordMatrix v.val *ᵥ l=0) (hno : NoTriple l)
    (h01 : inactive v 0 1) (h03 : inactive v 0 3) (h12 : inactive v 1 2) (h23 : inactive v 2 3) : False := by
  have hz := inactive_variation_test v l squareVar hm hp hsur hker hl hn hkl
    square_sym square_rows square_diag (square_support v h01 h03 h12 h23)
  have h0 := congrFun hz 0
  have h1 := congrFun hz 1
  norm_num [squareVar,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h0 h1
  have h02 : l 2=l 0 := by linarith only [h1]
  have h13 : l 3=l 1 := by linarith only [h0]
  obtain ⟨e,he,hzero⟩ := normalized_pair_stress v l hm hp hker hl hn hkl
  have a01 := hzero 0 1 (by decide) h01
  have a12 := hzero 1 2 (by decide) h12
  have a23 := hzero 2 3 (by decide) h23
  have a03 := hzero 0 3 (by decide) h03
  have a02 := he 0 2 (by decide)
  have a13 := he 1 3 (by decide)
  rw [h02] at a12 a23 a02
  rw [h13] at a23 a03 a13
  have heq := C53Stress.four_cycle_equal (l 0) (l 1) (e 0) (e 1) (e 2) (e 3)
    a01 (by nlinarith only [a12]) a23 (by nlinarith only [a03])
    (by nlinarith only [a02]) (by nlinarith only [a13])
  exact hno 0 1 2 (by decide) (by decide) (by decide) ⟨heq,heq.symm.trans h02.symm⟩

private def bowtieVar : M := fun i j =>
  if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) ∨ (i=3 ∧ j=4) ∨ (i=4 ∧ j=3) then 1
  else if (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨ (i=0 ∧ j=3) ∨ (i=3 ∧ j=0) ∨ (i=0 ∧ j=4) ∨ (i=4 ∧ j=0) then -1 else 0
private theorem bowtie_sym : bowtieVarᵀ=bowtieVar := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [bowtieVar,Matrix.transpose_apply]
private theorem bowtie_diag : ∀ i, bowtieVar i i=0 := by
  intro i; fin_cases i <;> norm_num [bowtieVar]
private theorem bowtie_rows : rowsZero bowtieVar := by
  change bowtieVar *ᵥ ones=0
  funext i
  simp only [Matrix.mulVec,dotProduct,ones,mul_one,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Pi.zero_apply]
  fin_cases i
  · change bowtieVar 0 0 + (bowtieVar 0 1 + (bowtieVar 0 2 + (bowtieVar 0 3 + (bowtieVar 0 4)))) = 0
    norm_num [bowtieVar]
  · change bowtieVar 1 0 + (bowtieVar 1 1 + (bowtieVar 1 2 + (bowtieVar 1 3 + (bowtieVar 1 4)))) = 0
    norm_num [bowtieVar]
  · change bowtieVar 2 0 + (bowtieVar 2 1 + (bowtieVar 2 2 + (bowtieVar 2 3 + (bowtieVar 2 4)))) = 0
    norm_num [bowtieVar]
  · change bowtieVar 3 0 + (bowtieVar 3 1 + (bowtieVar 3 2 + (bowtieVar 3 3 + (bowtieVar 3 4)))) = 0
    norm_num [bowtieVar]
  · change bowtieVar 4 0 + (bowtieVar 4 1 + (bowtieVar 4 2 + (bowtieVar 4 3 + (bowtieVar 4 4)))) = 0
    norm_num [bowtieVar]
private theorem bowtie_support (v : ZeroSum E3) (h01 : inactive v 0 1) (h02 : inactive v 0 2) (h03 : inactive v 0 3) (h04 : inactive v 0 4) (h12 : inactive v 1 2) (h34 : inactive v 3 4) :
    ∀ i j, i≠j → bowtieVar i j≠0 → ‖v.val i+v.val j‖^2≠1 := by
  intro i j hij hd
  fin_cases i <;> fin_cases j
  · exfalso; norm_num [bowtieVar] at hd
  · exact h01
  · exact h02
  · exact h03
  · exact h04
  · change ‖v.val 1+v.val 0‖^2≠1
    rw [add_comm (v.val 1) (v.val 0)]
    exact h01
  · exfalso; norm_num [bowtieVar] at hd
  · exact h12
  · exfalso; norm_num [bowtieVar] at hd
  · exfalso; norm_num [bowtieVar] at hd
  · change ‖v.val 2+v.val 0‖^2≠1
    rw [add_comm (v.val 2) (v.val 0)]
    exact h02
  · change ‖v.val 2+v.val 1‖^2≠1
    rw [add_comm (v.val 2) (v.val 1)]
    exact h12
  · exfalso; norm_num [bowtieVar] at hd
  · exfalso; norm_num [bowtieVar] at hd
  · exfalso; norm_num [bowtieVar] at hd
  · change ‖v.val 3+v.val 0‖^2≠1
    rw [add_comm (v.val 3) (v.val 0)]
    exact h03
  · exfalso; norm_num [bowtieVar] at hd
  · exfalso; norm_num [bowtieVar] at hd
  · exfalso; norm_num [bowtieVar] at hd
  · exact h34
  · change ‖v.val 4+v.val 0‖^2≠1
    rw [add_comm (v.val 4) (v.val 0)]
    exact h04
  · exfalso; norm_num [bowtieVar] at hd
  · exfalso; norm_num [bowtieVar] at hd
  · change ‖v.val 4+v.val 3‖^2≠1
    rw [add_comm (v.val 4) (v.val 3)]
    exact h34
  · exfalso; norm_num [bowtieVar] at hd

/-- Exclude the labeled bowtie configuration at the actual maximizer. -/
theorem bowtie_impossible (v : ZeroSum E3) (l : I → ℝ)
    (hm : C53.maximizes lengthSum zeroBody v.val) (hp : ∀ i, 0<‖v.val i‖)
    (hsur : Function.Surjective (coordMatrix v.val).mulVec)
    (hker : KernelSpan (coordMatrix v.val) l) (hl : ∑ i, l i=0)
    (hn : ∑ i, l i*l i=1) (hkl : coordMatrix v.val *ᵥ l=0) (hno : NoTriple l)
    (h01 : inactive v 0 1) (h02 : inactive v 0 2) (h03 : inactive v 0 3) (h04 : inactive v 0 4) (h12 : inactive v 1 2) (h34 : inactive v 3 4) : False := by
  have hz := inactive_variation_test v l bowtieVar hm hp hsur hker hl hn hkl
    bowtie_sym bowtie_rows bowtie_diag (bowtie_support v h01 h02 h03 h04 h12 h34)
  have h1 := congrFun hz 1
  have h2 := congrFun hz 2
  norm_num [bowtieVar,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h1 h2
  exact hno 0 1 2 (by decide) (by decide) (by decide) ⟨by linarith only [h2],by linarith only [h1,h2]⟩

/-- Exclude the labeled five-cycle using just the normalized stress
conditions. No auxiliary Gram variation is needed for this case. -/
theorem five_cycle_impossible (v : ZeroSum E3) (l : I → ℝ)
    (hm : C53.maximizes lengthSum zeroBody v.val) (hp : ∀ i, 0<‖v.val i‖)
    (hker : KernelSpan (coordMatrix v.val) l) (hl : ∑ i, l i=0)
    (hn : ∑ i, l i*l i=1) (hkl : coordMatrix v.val *ᵥ l=0) (hno : NoTriple l)
    (h01 : inactive v 0 1) (h12 : inactive v 1 2) (h23 : inactive v 2 3)
    (h34 : inactive v 3 4) (h40 : inactive v 4 0) : False := by
  obtain ⟨e,he,hzero⟩ := normalized_pair_stress v l hm hp hker hl hn hkl
  exact C53Stress.five_cycle_stress_impossible (l 0) (l 1) (l 2) (l 3) (l 4)
    (e 0) (e 1) (e 2) (e 3) (e 4)
    (hzero 0 1 (by decide) h01) (hzero 1 2 (by decide) h12)
    (hzero 2 3 (by decide) h23) (hzero 3 4 (by decide) h34)
    (hzero 4 0 (by decide) h40)
    (he 0 2 (by decide)) (he 1 3 (by decide)) (he 2 4 (by decide))
    (he 3 0 (by decide)) (he 4 1 (by decide))
    (hno 0 2 4 (by decide) (by decide) (by decide))
    (hno 1 3 0 (by decide) (by decide) (by decide))
    (hno 2 4 1 (by decide) (by decide) (by decide))
    (hno 3 0 2 (by decide) (by decide) (by decide))
    (hno 4 1 3 (by decide) (by decide) (by decide))

#print axioms noTriple_of_independent
#print axioms normalized_pair_stress
#print axioms square_impossible
#print axioms bowtie_impossible
#print axioms five_cycle_impossible
end C53ForbiddenGraphs
