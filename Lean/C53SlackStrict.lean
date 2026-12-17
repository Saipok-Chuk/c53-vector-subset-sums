import C53Gram
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Strict slack bound in Lemma 9. The combinatorial equality argument
uses the complements of the ten pairs; no graph classification is needed.
The final theorem applies to actual inner-product vectors with a nonzero
centered kernel direction. Existence of that direction in R³ is separate. -/
open scoped BigOperators
noncomputable section
namespace C53SlackStrict
open C53Reduction C53Slack

abbrev I := Fin 5
abbrev J := Fin 10

/-- Complements of 01,02,03,04,12,13,14,23,24,34 in this order. -/
def tri : J → Fin 3 → I :=
  ![![2,3,4], ![1,3,4], ![1,2,4], ![1,2,3], ![0,3,4],
    ![0,2,4], ![0,2,3], ![0,1,4], ![0,1,3], ![0,1,2]]

def onTri (e : J) (i : I) : Prop := ∃ k : Fin 3, tri e k=i

instance (e : J) (i : I) : Decidable (onTri e i) := by
  unfold onTri
  infer_instance

private theorem tri_intersection : ∀ e f : J, ∃ k m : Fin 3, tri e k=tri f m := by
  decide

def triSquare (l : I → ℝ) (e : J) : ℝ :=
  ∑ k : Fin 3, ∑ m : Fin 3, (l (tri e k)-l (tri e m))^2

def weightedEnergy (d : J → ℝ) (l : I → ℝ) : ℝ :=
  ∑ e : J, d e/4*triSquare l e

private theorem triSquare_nonneg (l : I → ℝ) (e : J) : 0≤triSquare l e := by
  unfold triSquare
  positivity

private theorem term_nonneg (d : J → ℝ) (l : I → ℝ) (hd : ∀ e, 0≤d e) (e : J) :
    0≤d e/4*triSquare l e :=
  mul_nonneg (div_nonneg (hd e) (by norm_num)) (triSquare_nonneg l e)

theorem weightedEnergy_nonneg (d : J → ℝ) (l : I → ℝ) (hd : ∀ e, 0≤d e) :
    0≤weightedEnergy d l :=
  Finset.sum_nonneg (fun e _ => term_nonneg d l hd e)

/-- Every positive-slack triangle is constant along a zero-energy direction. -/
theorem triangle_constant (d : J → ℝ) (l : I → ℝ) (hd : ∀ e, 0≤d e)
    (he : weightedEnergy d l=0) (e : J) (hp : 0<d e) (k m : Fin 3) :
    l (tri e k)=l (tri e m) := by
  have hle : d e/4*triSquare l e≤weightedEnergy d l :=
    Finset.single_le_sum (fun j _ => term_nonneg d l hd j) (Finset.mem_univ e)
  rw [he] at hle
  have hz : triSquare l e=0 := by
    by_contra h
    have hh : 0<triSquare l e := lt_of_le_of_ne (triSquare_nonneg l e) (Ne.symm h)
    exact (not_lt_of_ge hle) (mul_pos (by positivity) hh)
  have hrow : (∑ j : Fin 3, (l (tri e k)-l (tri e j))^2)≤triSquare l e :=
    Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun t _ => sq_nonneg (l (tri e j)-l (tri e t)))) (Finset.mem_univ k)
  have hentry : (l (tri e k)-l (tri e m))^2≤∑ j : Fin 3, (l (tri e k)-l (tri e j))^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (l (tri e k)-l (tri e j))) (Finset.mem_univ m)
  have hzero : (l (tri e k)-l (tri e m))^2=0 := by
    rw [hz] at hrow
    exact le_antisymm (hentry.trans hrow) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)

/-- If each vertex belongs to some positive-slack triangle, all coordinates
coincide. Two such triangles necessarily intersect on five vertices. -/
theorem constant_of_cover (d : J → ℝ) (l : I → ℝ) (hd : ∀ e, 0≤d e)
    (he : weightedEnergy d l=0)
    (hc : ∀ i : I, ∃ e : J, 0<d e ∧ onTri e i) : ∀ i j, l i=l j := by
  intro i j
  obtain ⟨e,he',k,hk⟩ := hc i
  obtain ⟨f,hf',m,hm⟩ := hc j
  obtain ⟨a,b,hab⟩ := tri_intersection e f
  rw [← hk,← hm,triangle_constant d l hd he e he' k a,hab]
  exact triangle_constant d l hd he f hf' b m

/-- Strictness of the slack bound, in finite scalar form. -/
theorem strict_bound (d : J → ℝ) (l x : I → ℝ) (t : ℝ)
    (hd : ∀ e, 0≤d e) (hx : ∀ i, 0<x i)
    (ht : t=∑ e, d e) (hl : ∑ i, l i=0) (hn : 0<∑ i, (l i)^2)
    (hxi : ∀ i, x i=(2+t)/3-∑ e, if onTri e i then 0 else d e)
    (hk : 0=(1-t)*(5/6)*(∑ i, (l i)^2)+weightedEnergy d l) : 1<t := by
  classical
  have hE := weightedEnergy_nonneg d l hd
  by_contra! hle
  have ht1 : t=1 := by
    by_contra hne
    have hlt : t<1 := lt_of_le_of_ne hle hne
    have hp : 0<(1-t)*(5/6)*(∑ i, (l i)^2) :=
      mul_pos (mul_pos (sub_pos.mpr hlt) (by norm_num)) hn
    linarith
  have hzero : weightedEnergy d l=0 := by rw [ht1] at hk; norm_num at hk; linarith
  have hcover : ∀ i : I, ∃ e : J, 0<d e ∧ onTri e i := by
    intro i
    by_contra hbad
    have hnon : (∑ e : J, if onTri e i then d e else 0)≤0 := by
      apply Finset.sum_nonpos
      intro e _
      split_ifs with h
      · by_contra! hp
        exact hbad ⟨e,hp,h⟩
      · exact le_rfl
    have hsplit : (∑ e : J, if onTri e i then d e else 0)+
        (∑ e : J, if onTri e i then 0 else d e)=∑ e, d e := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> ring
    have hi := hxi i
    rw [ht1] at hi ht
    linarith only [hi,ht,hsplit,hnon,hx i]
  have hc := constant_of_cover d l hd hzero hcover
  have heq : ∀ i, l i=l 0 := fun i => hc i 0
  have h0 : l 0=0 := by
    norm_num [heq,Finset.sum_const,nsmul_eq_mul] at hl
    <;> linarith
  simp [heq,h0] at hn



/-- Concrete-index expansions keep `rw` and ring tactics from treating
`Fin.succ` and numeral applications as different atoms. -/
private theorem sum5_numerals {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4)))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;> rfl

private theorem sum10_numerals {A : Type*} [AddCommMonoid A] (f : Fin 10 → A) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;> rfl

section Actual
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual slacks, in the same order as `tri`. -/
def d (v : Tuple E) : J → ℝ :=
  ![delta v 0 1, delta v 0 2, delta v 0 3, delta v 0 4, delta v 1 2, delta v 1 3, delta v 1 4, delta v 2 3, delta v 2 4, delta v 3 4]

private theorem degree_as_sum (v : Tuple E) (i : I) :
    degree v i=(∑ j : I, delta v i j)-delta v i i := by
  unfold degree
  have h := Finset.sum_erase_add (Finset.univ : Finset I) (fun j => delta v i j) (Finset.mem_univ i)
  linarith only [h]

private theorem degree0 (v : Tuple E) : degree v 0 = (d v 0) + (d v 1) + (d v 2) + (d v 3) := by
  rw [degree_as_sum]
  simp only [sum5_numerals,sum10_numerals,add_zero]
  simp [d]
  <;> ring

private theorem degree1 (v : Tuple E) : degree v 1 = (d v 0) + (d v 4) + (d v 5) + (d v 6) := by
  rw [degree_as_sum]
  simp only [sum5_numerals,sum10_numerals,add_zero]
  rw [delta_symm v 1 0]
  simp [d]
  <;> ring

private theorem degree2 (v : Tuple E) : degree v 2 = (d v 1) + (d v 4) + (d v 7) + (d v 8) := by
  rw [degree_as_sum]
  simp only [sum5_numerals,sum10_numerals,add_zero]
  rw [delta_symm v 2 0]
  rw [delta_symm v 2 1]
  simp [d]
  <;> ring

private theorem degree3 (v : Tuple E) : degree v 3 = (d v 2) + (d v 5) + (d v 7) + (d v 9) := by
  rw [degree_as_sum]
  simp only [sum5_numerals,sum10_numerals,add_zero]
  rw [delta_symm v 3 0]
  rw [delta_symm v 3 1]
  rw [delta_symm v 3 2]
  simp [d]
  <;> ring

private theorem degree4 (v : Tuple E) : degree v 4 = (d v 3) + (d v 6) + (d v 8) + (d v 9) := by
  rw [degree_as_sum]
  simp only [sum5_numerals,sum10_numerals,add_zero]
  rw [delta_symm v 4 0]
  rw [delta_symm v 4 1]
  rw [delta_symm v 4 2]
  rw [delta_symm v 4 3]
  simp [d]
  <;> ring

private theorem total_explicit (v : Tuple E) :
    T v = ∑ e, d v e := by
  unfold T
  simp only [sum5_numerals,sum10_numerals,add_zero]
  rw [degree0,degree1,degree2,degree3,degree4]
  ring

private theorem degree_complement (v : Tuple E) (i : I) :
    degree v i=∑ e : J, if onTri e i then 0 else d v e := by
  classical
  fin_cases i
  · change degree v 0 = ∑ e : J, if onTri e 0 then 0 else d v e
    rw [degree0]
    simp only [sum5_numerals,sum10_numerals,add_zero]
    change _ = ((if onTri 0 0 then 0 else d v 0) + ((if onTri 1 0 then 0 else d v 1) + ((if onTri 2 0 then 0 else d v 2) + ((if onTri 3 0 then 0 else d v 3) + ((if onTri 4 0 then 0 else d v 4) + ((if onTri 5 0 then 0 else d v 5) + ((if onTri 6 0 then 0 else d v 6) + ((if onTri 7 0 then 0 else d v 7) + ((if onTri 8 0 then 0 else d v 8) + (if onTri 9 0 then 0 else d v 9))))))))))
    have h0 : ¬ onTri 0 0 := by decide
    have h1 : ¬ onTri 1 0 := by decide
    have h2 : ¬ onTri 2 0 := by decide
    have h3 : ¬ onTri 3 0 := by decide
    have h4 : onTri 4 0 := by decide
    have h5 : onTri 5 0 := by decide
    have h6 : onTri 6 0 := by decide
    have h7 : onTri 7 0 := by decide
    have h8 : onTri 8 0 := by decide
    have h9 : onTri 9 0 := by decide
    simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_pos h5, if_pos h6, if_pos h7, if_pos h8, if_pos h9] <;> ring
  · change degree v 1 = ∑ e : J, if onTri e 1 then 0 else d v e
    rw [degree1]
    simp only [sum5_numerals,sum10_numerals,add_zero]
    change _ = ((if onTri 0 1 then 0 else d v 0) + ((if onTri 1 1 then 0 else d v 1) + ((if onTri 2 1 then 0 else d v 2) + ((if onTri 3 1 then 0 else d v 3) + ((if onTri 4 1 then 0 else d v 4) + ((if onTri 5 1 then 0 else d v 5) + ((if onTri 6 1 then 0 else d v 6) + ((if onTri 7 1 then 0 else d v 7) + ((if onTri 8 1 then 0 else d v 8) + (if onTri 9 1 then 0 else d v 9))))))))))
    have h0 : ¬ onTri 0 1 := by decide
    have h1 : onTri 1 1 := by decide
    have h2 : onTri 2 1 := by decide
    have h3 : onTri 3 1 := by decide
    have h4 : ¬ onTri 4 1 := by decide
    have h5 : ¬ onTri 5 1 := by decide
    have h6 : ¬ onTri 6 1 := by decide
    have h7 : onTri 7 1 := by decide
    have h8 : onTri 8 1 := by decide
    have h9 : onTri 9 1 := by decide
    simp only [if_neg h0, if_pos h1, if_pos h2, if_pos h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7, if_pos h8, if_pos h9] <;> ring
  · change degree v 2 = ∑ e : J, if onTri e 2 then 0 else d v e
    rw [degree2]
    simp only [sum5_numerals,sum10_numerals,add_zero]
    change _ = ((if onTri 0 2 then 0 else d v 0) + ((if onTri 1 2 then 0 else d v 1) + ((if onTri 2 2 then 0 else d v 2) + ((if onTri 3 2 then 0 else d v 3) + ((if onTri 4 2 then 0 else d v 4) + ((if onTri 5 2 then 0 else d v 5) + ((if onTri 6 2 then 0 else d v 6) + ((if onTri 7 2 then 0 else d v 7) + ((if onTri 8 2 then 0 else d v 8) + (if onTri 9 2 then 0 else d v 9))))))))))
    have h0 : onTri 0 2 := by decide
    have h1 : ¬ onTri 1 2 := by decide
    have h2 : onTri 2 2 := by decide
    have h3 : onTri 3 2 := by decide
    have h4 : ¬ onTri 4 2 := by decide
    have h5 : onTri 5 2 := by decide
    have h6 : onTri 6 2 := by decide
    have h7 : ¬ onTri 7 2 := by decide
    have h8 : ¬ onTri 8 2 := by decide
    have h9 : onTri 9 2 := by decide
    simp only [if_pos h0, if_neg h1, if_pos h2, if_pos h3, if_neg h4, if_pos h5, if_pos h6, if_neg h7, if_neg h8, if_pos h9] <;> ring
  · change degree v 3 = ∑ e : J, if onTri e 3 then 0 else d v e
    rw [degree3]
    simp only [sum5_numerals,sum10_numerals,add_zero]
    change _ = ((if onTri 0 3 then 0 else d v 0) + ((if onTri 1 3 then 0 else d v 1) + ((if onTri 2 3 then 0 else d v 2) + ((if onTri 3 3 then 0 else d v 3) + ((if onTri 4 3 then 0 else d v 4) + ((if onTri 5 3 then 0 else d v 5) + ((if onTri 6 3 then 0 else d v 6) + ((if onTri 7 3 then 0 else d v 7) + ((if onTri 8 3 then 0 else d v 8) + (if onTri 9 3 then 0 else d v 9))))))))))
    have h0 : onTri 0 3 := by decide
    have h1 : onTri 1 3 := by decide
    have h2 : ¬ onTri 2 3 := by decide
    have h3 : onTri 3 3 := by decide
    have h4 : onTri 4 3 := by decide
    have h5 : ¬ onTri 5 3 := by decide
    have h6 : onTri 6 3 := by decide
    have h7 : ¬ onTri 7 3 := by decide
    have h8 : onTri 8 3 := by decide
    have h9 : ¬ onTri 9 3 := by decide
    simp only [if_pos h0, if_pos h1, if_neg h2, if_pos h3, if_pos h4, if_neg h5, if_pos h6, if_neg h7, if_pos h8, if_neg h9] <;> ring
  · change degree v 4 = ∑ e : J, if onTri e 4 then 0 else d v e
    rw [degree4]
    simp only [sum5_numerals,sum10_numerals,add_zero]
    change _ = ((if onTri 0 4 then 0 else d v 0) + ((if onTri 1 4 then 0 else d v 1) + ((if onTri 2 4 then 0 else d v 2) + ((if onTri 3 4 then 0 else d v 3) + ((if onTri 4 4 then 0 else d v 4) + ((if onTri 5 4 then 0 else d v 5) + ((if onTri 6 4 then 0 else d v 6) + ((if onTri 7 4 then 0 else d v 7) + ((if onTri 8 4 then 0 else d v 8) + (if onTri 9 4 then 0 else d v 9))))))))))
    have h0 : onTri 0 4 := by decide
    have h1 : onTri 1 4 := by decide
    have h2 : onTri 2 4 := by decide
    have h3 : ¬ onTri 3 4 := by decide
    have h4 : onTri 4 4 := by decide
    have h5 : onTri 5 4 := by decide
    have h6 : ¬ onTri 6 4 := by decide
    have h7 : onTri 7 4 := by decide
    have h8 : ¬ onTri 8 4 := by decide
    have h9 : ¬ onTri 9 4 := by decide
    simp only [if_pos h0, if_pos h1, if_pos h2, if_neg h3, if_pos h4, if_pos h5, if_neg h6, if_pos h7, if_neg h8, if_neg h9] <;> ring

private theorem energy_explicit (d : J → ℝ) (l : I → ℝ) :
    weightedEnergy d l=C53Gram.triangleEnergy (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) (d 8) (d 9) (l 0) (l 1) (l 2) (l 3) (l 4) := by
  simp [weightedEnergy,triSquare,tri,C53Gram.triangleEnergy,Fin.sum_univ_succ]
  <;> ring

private theorem pair_inner (v : Tuple E) (i j : I) :
    inner ℝ (v i) (v j)=(1-delta v i j-x v i-x v j)/2 := by
  unfold delta x
  rw [norm_add_sq_real]
  ring

/-- The quadratic form in the existing scalar certificate is the squared
norm of the actual weighted vector sum. -/
theorem actual_quadratic (v : Tuple E) (l : I → ℝ) :
    ‖∑ i, l i • v i‖^2 = C53Gram.quadratic (x v 0) (x v 1) (x v 2) (x v 3) (x v 4) (d v 0) (d v 1) (d v 2) (d v 3) (d v 4) (d v 5) (d v 6) (d v 7) (d v 8) (d v 9) (l 0) (l 1) (l 2) (l 3) (l 4) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum5_numerals, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, add_zero]
  rw [real_inner_comm (v 0) (v 1)]
  rw [real_inner_comm (v 0) (v 2)]
  rw [real_inner_comm (v 0) (v 3)]
  rw [real_inner_comm (v 0) (v 4)]
  rw [real_inner_comm (v 1) (v 2)]
  rw [real_inner_comm (v 1) (v 3)]
  rw [real_inner_comm (v 1) (v 4)]
  rw [real_inner_comm (v 2) (v 3)]
  rw [real_inner_comm (v 2) (v 4)]
  rw [real_inner_comm (v 3) (v 4)]
  rw [pair_inner v 0 1]
  rw [pair_inner v 0 2]
  rw [pair_inner v 0 3]
  rw [pair_inner v 0 4]
  rw [pair_inner v 1 2]
  rw [pair_inner v 1 3]
  rw [pair_inner v 1 4]
  rw [pair_inner v 2 3]
  rw [pair_inner v 2 4]
  rw [pair_inner v 3 4]
  simp only [real_inner_self_eq_norm_sq]
  simp [C53Gram.quadratic,x,d]
  <;> ring

/-- Lemma 9's strict inequality for genuine feasible vectors and a
nonzero centered kernel vector. No global-maximality assumption is needed. -/
theorem actual_strict_slack (v : Tuple E) (l : I → ℝ)
    (hv : v∈zeroBody) (hpos : ∀ i, 0<‖v i‖)
    (hl : ∑ i, l i=0) (hn : 0<∑ i, (l i)^2)
    (hk : (∑ i, l i • v i)=0) : 1<T v := by
  have hd : ∀ e : J, 0≤d v e := by
    intro e
    fin_cases e
    · change 0≤1-‖v 0+v 1‖^2
      have h := hv.2.2 0 1 (by decide)
      have hprod := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (by norm_num : (0:ℝ)≤1) (norm_nonneg (v 0+v 1)))
      nlinarith only [hprod]
    · change 0≤1-‖v 0+v 2‖^2
      have h := hv.2.2 0 2 (by decide)
      have hprod := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (by norm_num : (0:ℝ)≤1) (norm_nonneg (v 0+v 2)))
      nlinarith only [hprod]
    · change 0≤1-‖v 0+v 3‖^2
      have h := hv.2.2 0 3 (by decide)
      have hprod := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (by norm_num : (0:ℝ)≤1) (norm_nonneg (v 0+v 3)))
      nlinarith only [hprod]
    · change 0≤1-‖v 0+v 4‖^2
      have h := hv.2.2 0 4 (by decide)
      have hprod := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (by norm_num : (0:ℝ)≤1) (norm_nonneg (v 0+v 4)))
      nlinarith only [hprod]
    · change 0≤1-‖v 1+v 2‖^2
      have h := hv.2.2 1 2 (by decide)
      have hprod := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (by norm_num : (0:ℝ)≤1) (norm_nonneg (v 1+v 2)))
      nlinarith only [hprod]
    · change 0≤1-‖v 1+v 3‖^2
      have h := hv.2.2 1 3 (by decide)
      have hprod := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (by norm_num : (0:ℝ)≤1) (norm_nonneg (v 1+v 3)))
      nlinarith only [hprod]
    · change 0≤1-‖v 1+v 4‖^2
      have h := hv.2.2 1 4 (by decide)
      have hprod := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (by norm_num : (0:ℝ)≤1) (norm_nonneg (v 1+v 4)))
      nlinarith only [hprod]
    · change 0≤1-‖v 2+v 3‖^2
      have h := hv.2.2 2 3 (by decide)
      have hprod := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (by norm_num : (0:ℝ)≤1) (norm_nonneg (v 2+v 3)))
      nlinarith only [hprod]
    · change 0≤1-‖v 2+v 4‖^2
      have h := hv.2.2 2 4 (by decide)
      have hprod := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (by norm_num : (0:ℝ)≤1) (norm_nonneg (v 2+v 4)))
      nlinarith only [hprod]
    · change 0≤1-‖v 3+v 4‖^2
      have h := hv.2.2 3 4 (by decide)
      have hprod := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (by norm_num : (0:ℝ)≤1) (norm_nonneg (v 3+v 4)))
      nlinarith only [hprod]
  have hxi : ∀ i, x v i=(2+T v)/3-∑ e, if onTri e i then 0 else d v e := by
    intro i
    rw [← degree_complement]
    exact (slack_identities v hv.1).2 i
  have ht := total_explicit v
  have hq := actual_quadratic v l
  rw [hk] at hq
  norm_num at hq
  have ht' : T v = (d v 0) + (d v 1) + (d v 2) + (d v 3) + (d v 4) + (d v 5) + (d v 6) + (d v 7) + (d v 8) + (d v 9) := by
    rw [ht]
    simp only [sum5_numerals,sum10_numerals,add_zero]
    ring
  have hx0 : x v 0=(2+T v)/3-((d v 0) + (d v 1) + (d v 2) + (d v 3)) := by
    rw [← degree0]
    exact (slack_identities v hv.1).2 0
  have hx1 : x v 1=(2+T v)/3-((d v 0) + (d v 4) + (d v 5) + (d v 6)) := by
    rw [← degree1]
    exact (slack_identities v hv.1).2 1
  have hx2 : x v 2=(2+T v)/3-((d v 1) + (d v 4) + (d v 7) + (d v 8)) := by
    rw [← degree2]
    exact (slack_identities v hv.1).2 2
  have hx3 : x v 3=(2+T v)/3-((d v 2) + (d v 5) + (d v 7) + (d v 9)) := by
    rw [← degree3]
    exact (slack_identities v hv.1).2 3
  have hx4 : x v 4=(2+T v)/3-((d v 3) + (d v 6) + (d v 8) + (d v 9)) := by
    rw [← degree4]
    exact (slack_identities v hv.1).2 4
  have hdec := C53Gram.quadratic_decomposition (x v 0) (x v 1) (x v 2) (x v 3) (x v 4) (d v 0) (d v 1) (d v 2) (d v 3) (d v 4) (d v 5) (d v 6) (d v 7) (d v 8) (d v 9) (l 0) (l 1) (l 2) (l 3) (l 4) (T v) ht' hx0 hx1 hx2 hx3 hx4
  have hls : l 0+l 1+l 2+l 3+l 4=0 := by
    have h := hl
    rw [sum5_numerals] at h
    linarith only [h]
  rw [hls] at hdec
  norm_num at hdec
  have hsq : (∑ i : I, (l i)^2)=l 0^2+l 1^2+l 2^2+l 3^2+l 4^2 := by
    simp only [sum5_numerals,sum10_numerals,add_zero]
    ring
  apply strict_bound (d v) l (x v) (T v) hd (fun i => sq_pos_of_pos (hpos i)) ht hl hn hxi
  rw [hsq,energy_explicit]
  exact hq.trans hdec

#print axioms strict_bound
#print axioms actual_quadratic
#print axioms actual_strict_slack
end Actual
end C53SlackStrict
