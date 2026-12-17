import C53FeasibleFamily
import Mathlib.Tactic.Linarith

/-! Last unit-singleton obstruction in paper Lemma 8. A feasible zero-sum
five-tuple with positive lengths cannot contain three unit vectors. -/
open scoped BigOperators
noncomputable section
namespace C53UnitSingletons
open C53Reduction C53Existence

private theorem pair_sq_le (v : Tuple E3) (hv : v∈zeroBody) (i j : Fin 5) (hij : i≠j) :
    ‖v i+v j‖^2≤1 := by
  have h := hv.2.2 i j hij
  have hm := mul_nonneg (sub_nonneg.mpr h) (show 0≤1+‖v i+v j‖ by positivity)
  nlinarith only [hm]

/-- The paper's three-unit-singleton argument, with actual vector sums. -/
theorem no_three_unit (v : Tuple E3) (hv : v∈zeroBody) (hp : ∀ i, 0<‖v i‖)
    (i j k : Fin 5) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hi : ‖v i‖=1) (hj : ‖v j‖=1) (hk : ‖v k‖=1) : False := by
  classical
  have h1 := pair_sq_le v hv i j hij
  have h2 := pair_sq_le v hv i k hik
  have h3 := pair_sq_le v hv j k hjk
  rw [norm_add_sq_real,hi,hj] at h1
  rw [norm_add_sq_real,hi,hk] at h2
  rw [norm_add_sq_real,hj,hk] at h3
  have hzero : v i+v j+v k=0 := by
    have hh : ‖v i+v j+v k‖^2≤0 := by
      rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,hi,hj,hk]
      nlinarith only [h1,h2,h3]
    have hn : ‖v i+v j+v k‖=0 := by
      nlinarith only [hh,sq_nonneg ‖v i+v j+v k‖]
    exact norm_eq_zero.mp hn
  let s : Finset (Fin 5) := {i,j,k}
  have hs : s.card=3 := by simp [s,hij,hik,hjk]
  have hs0 : ∑ t∈s, v t=0 := by
    simpa [s,hij,hik,hjk,add_assoc] using hzero
  have hcc : sᶜ.card=2 := by simp [Finset.card_compl,hs]
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hcc
  have ha : a∉s := by
    have hh : a∈sᶜ := by rw [he]; simp
    simpa using hh
  have hb : b∉s := by
    have hh : b∈sᶜ := by rw [he]; simp
    simpa using hh
  have hia : i≠a := by intro h; apply ha; rw [← h]; simp [s]
  have hib : i≠b := by intro h; apply hb; rw [← h]; simp [s]
  have hsum := Finset.sum_compl_add_sum s v
  rw [hs0,add_zero,he,show (∑ t : Fin 5, v t)=0 from hv.1] at hsum
  have hab0 : v a+v b=0 := by simpa [hab] using hsum
  have hvb : v b= -v a := by
    calc
      v b = -v a + (v a+v b) := by abel
      _ = -v a := by rw [hab0,add_zero]
  have h4 := pair_sq_le v hv i a hia
  have h5 := pair_sq_le v hv i b hib
  rw [norm_add_sq_real,hi] at h4
  rw [hvb,← sub_eq_add_neg,norm_sub_sq_real,hi] at h5
  have ha0 := hp a
  nlinarith only [h4,h5,sq_pos_of_pos ha0]

/-- At a genuine maximum, positivity is already a theorem, not an input. -/
theorem at_maximum (v : Tuple E3) (hm : C53.maximizes lengthSum zeroBody v)
    (i j k : Fin 5) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hi : ‖v i‖=1) (hj : ‖v j‖=1) (hk : ‖v k‖=1) : False :=
  no_three_unit v hm.1 (C53FeasibleFamily.positive_at_maximum v hm) i j k hij hik hjk hi hj hk

#print axioms no_three_unit
#print axioms at_maximum
end C53UnitSingletons
