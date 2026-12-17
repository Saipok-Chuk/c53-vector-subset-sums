import C53Target
import C53Slack
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Lift the original, already checked coefficient table to actual
EuclideanSpace vectors. This closes the existence/feasibility side of
Lemma 3, not the converse classification of Y. -/
open scoped BigOperators
noncomputable section
namespace C53FeasibleFamily
open C53Reduction C53Existence

def embed (r : ℝ) (u : C53.Triple) : E3 := WithLp.toLp 2
  ![u.1*Real.sqrt (1-r)/(2*Real.sqrt (3+r)),
    u.2.1*Real.sqrt (12*r)/(2*Real.sqrt (3+r)),u.2.2/2]

def coeff (r : ℝ) : Fin 5 → C53.Triple :=
  ![C53.u0 r,C53.u1 r,C53.u2 r,C53.u3 r,C53.u4 r]

def family (r : ℝ) : Tuple E3 := fun i => embed r (coeff r i)

@[simp] theorem embed_plus (r : ℝ) (u v : C53.Triple) :
    embed r (C53.plus u v)=embed r u+embed r v := by
  ext i
  fin_cases i <;> simp [embed,C53.plus,add_mul,add_div]

@[simp] theorem embed_zero (r : ℝ) : embed r (0,0,0)=0 := by
  ext i
  fin_cases i <;> simp [embed]

/-- The coefficient-space norm was a weighted quadratic form; the actual
Euclidean norm is that form divided by the square of the scaling factor. -/
theorem norm_sq_embed (r : ℝ) (u : C53.Triple) (hr : 0≤r) (hr1 : r≤1) :
    ‖embed r u‖^2=C53.sq r u/(4*(3+r)) := by
  have h3 : 0<3+r := by linarith
  have hs3 := Real.sq_sqrt h3.le
  have hs1 := Real.sq_sqrt (show 0≤1-r by linarith)
  have hs12 := Real.sq_sqrt (show 0≤12*r by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change (u.1*Real.sqrt (1-r)/(2*Real.sqrt (3+r)))^2+
    ((u.2.1*Real.sqrt (12*r)/(2*Real.sqrt (3+r)))^2+(u.2.2/2)^2)=_
  simp only [div_pow,mul_pow,hs1,hs12,hs3,C53.sq]
  field_simp [ne_of_gt h3] <;> ring

theorem family_zero_sum (r : ℝ) : total (family r)=0 := by
  have h := congrArg (embed r) (C53.family_zero_sum r)
  simp only [embed_plus,embed_zero] at h
  unfold total
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change embed r (C53.u0 r)+(embed r (C53.u1 r)+(embed r (C53.u2 r)+
    (embed r (C53.u3 r)+embed r (C53.u4 r))))=0
  simpa only [add_assoc] using h

private theorem norm_le_one_of_sq (v : E3) (h : ‖v‖^2≤1) : ‖v‖≤1 := by
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) (show 0<‖v‖+1 by linarith)
  nlinarith only [hp,h]

/-- The five singleton and ten pair bounds hold for actual Euclidean
vectors, not only for the unscaled tuple of polynomial coefficients. -/
theorem family_feasible (r : ℝ) (hr : 0≤r) (hr1 : r≤1) : family r∈zeroBody := by
  have hden : 0<4*(3+r) := by linarith
  obtain ⟨h0,h1,h2,h3,h4,h01,h02,h03,h04,h12,h13,h14,h23,h24,h34⟩ := C53.squared_norm_table r
  obtain ⟨b0,b4,b2,b01,b23⟩ := C53.unscaled_table_bounds r hr hr1
  refine ⟨family_zero_sum r,?_,?_⟩
  · intro i
    apply norm_le_one_of_sq
    change ‖embed r (coeff r i)‖^2≤1
    rw [norm_sq_embed r _ hr hr1]
    apply (div_le_iff₀ hden).2
    rw [one_mul]
    fin_cases i
    · exact h0.le.trans b0
    · exact h1.le.trans b0
    · exact h2.le.trans b2
    · exact h3.le
    · exact h4.le.trans b4
  · intro i j hij
    apply norm_le_one_of_sq
    change ‖embed r (coeff r i)+embed r (coeff r j)‖^2≤1
    rw [← embed_plus,norm_sq_embed r _ hr hr1]
    apply (div_le_iff₀ hden).2
    rw [one_mul]
    have comm (u v : C53.Triple) : C53.plus u v=C53.plus v u := by
      simp [C53.plus,add_comm]
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact h01.le.trans b01
    · exact h02.le
    · exact h03.le
    · exact h04.le
    · change C53.sq r (C53.plus (C53.u1 r) (C53.u0 r))≤_
      rw [comm (C53.u1 r) (C53.u0 r)]
      exact h01.le.trans b01
    · exact False.elim (hij rfl)
    · exact h12.le
    · exact h13.le
    · exact h14.le
    · change C53.sq r (C53.plus (C53.u2 r) (C53.u0 r))≤_
      rw [comm (C53.u2 r) (C53.u0 r)]
      exact h02.le
    · change C53.sq r (C53.plus (C53.u2 r) (C53.u1 r))≤_
      rw [comm (C53.u2 r) (C53.u1 r)]
      exact h12.le
    · exact False.elim (hij rfl)
    · exact h23.le.trans b23
    · exact h24.le.trans b2
    · change C53.sq r (C53.plus (C53.u3 r) (C53.u0 r))≤_
      rw [comm (C53.u3 r) (C53.u0 r)]
      exact h03.le
    · change C53.sq r (C53.plus (C53.u3 r) (C53.u1 r))≤_
      rw [comm (C53.u3 r) (C53.u1 r)]
      exact h13.le
    · change C53.sq r (C53.plus (C53.u3 r) (C53.u2 r))≤_
      rw [comm (C53.u3 r) (C53.u2 r)]
      exact h23.le.trans b23
    · exact False.elim (hij rfl)
    · exact h34.le
    · change C53.sq r (C53.plus (C53.u4 r) (C53.u0 r))≤_
      rw [comm (C53.u4 r) (C53.u0 r)]
      exact h04.le
    · change C53.sq r (C53.plus (C53.u4 r) (C53.u1 r))≤_
      rw [comm (C53.u4 r) (C53.u1 r)]
      exact h14.le
    · change C53.sq r (C53.plus (C53.u4 r) (C53.u2 r))≤_
      rw [comm (C53.u4 r) (C53.u2 r)]
      exact h24.le.trans b2
    · change C53.sq r (C53.plus (C53.u4 r) (C53.u3 r))≤_
      rw [comm (C53.u4 r) (C53.u3 r)]
      exact h34.le
    · exact False.elim (hij rfl)

private theorem norm_eq_sqrt (v : E3) (a : ℝ) (h : ‖v‖^2=a) : ‖v‖=Real.sqrt a := by
  rw [← h,Real.sqrt_sq (norm_nonneg v)]

/-- Exact objective of the family, in the common EuclideanSpace model. -/
theorem family_length (r : ℝ) (hr : 0≤r) (hr1 : r≤1) :
    lengthSum (family r)=C53Scalar.psi r := by
  have hden : (4*(3+r):ℝ)≠0 := by linarith
  have hden' : (3+r:ℝ)≠0 := by linarith
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := C53.squared_norm_table r
  have n0 : ‖family r 0‖^2=r := by
    change ‖embed r (C53.u0 r)‖^2=_
    rw [norm_sq_embed r _ hr hr1,h0]
    field_simp [hden,hden'] <;> ring
  have l0 := norm_eq_sqrt _ _ n0
  have n1 : ‖family r 1‖^2=r := by
    change ‖embed r (C53.u1 r)‖^2=_
    rw [norm_sq_embed r _ hr hr1,h1]
    field_simp [hden,hden'] <;> ring
  have l1 := norm_eq_sqrt _ _ n1
  have n2 : ‖family r 2‖^2=C53Scalar.f r := by
    change ‖embed r (C53.u2 r)‖^2=_
    rw [norm_sq_embed r _ hr hr1,h2]
    unfold C53Scalar.f
    field_simp [hden,hden'] <;> ring
  have l2 := norm_eq_sqrt _ _ n2
  have n3 : ‖family r 3‖^2=1 := by
    change ‖embed r (C53.u3 r)‖^2=_
    rw [norm_sq_embed r _ hr hr1,h3]
    field_simp [hden,hden'] <;> ring
  have l3 := norm_eq_sqrt _ _ n3
  have n4 : ‖family r 4‖^2=1-r := by
    change ‖embed r (C53.u4 r)‖^2=_
    rw [norm_sq_embed r _ hr hr1,h4]
    field_simp [hden,hden'] <;> ring
  have l4 := norm_eq_sqrt _ _ n4
  unfold lengthSum C53Scalar.psi
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change ‖family r 0‖+(‖family r 1‖+(‖family r 2‖+(‖family r 3‖+‖family r 4‖)))=_
  rw [l0,l1,l2,l3,l4,Real.sqrt_one]
  ring

/-- The comparison value is achieved by a feasible actual vector tuple. -/
theorem actual_threshold (v : Tuple E3) (hmax : C53.maximizes lengthSum zeroBody v) :
    (731/200:ℝ)<lengthSum v := by
  have hf := hmax.2 (family (1/2)) (family_feasible (1/2) (by norm_num) (by norm_num))
  rw [family_length (1/2) (by norm_num) (by norm_num)] at hf
  have he : C53Scalar.psi (1/2)=1+(3/2:ℝ)*Real.sqrt 2+Real.sqrt (2/7) := by
    have hroot : Real.sqrt (1/2)=Real.sqrt 2/2 := by
      rw [show (1/2:ℝ)=2/(2^2) by norm_num,Real.sqrt_div (by norm_num : (0:ℝ)≤2),Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
    have hhalf : 1-(1/2:ℝ)=1/2 := by norm_num
    have hf : C53Scalar.f (1/2)=2/7 := by norm_num [C53Scalar.f]
    unfold C53Scalar.psi
    rw [hhalf,hf,hroot]
    ring
  rw [he] at hf
  exact C53Scalar.threshold_stronger.trans_le hf

/-- With a zero component the other four vectors have total squared
length at most three: use the pair row of any other vertex and remove
its pair with the zero component. Cauchy--Schwarz then bounds total length. -/
theorem zero_component_bound (v : Tuple E3) (hv : v∈zeroBody) (i : Fin 5)
    (hi : v i=0) : (lengthSum v)^2≤12 := by
  classical
  have hex : ∀ a : Fin 5, ∃ b : Fin 5, b≠a := by decide
  obtain ⟨j,hji⟩ := hex i
  let s := (Finset.univ.erase j).erase i
  have hmem : i∈(Finset.univ : Finset (Fin 5)).erase j := by simp [Ne.symm hji]
  have hs : s.card=3 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem hmem]
    simp
  have he := Finset.sum_erase_add (Finset.univ.erase j)
    (fun k => ‖v j+v k‖^2) hmem
  rw [C53Slack.pair_row_sum v hv.1 j,hi,add_zero] at he
  have hx : (∑ k∈s, ‖v j+v k‖^2)=C53Slack.Xsum v := by
    change (∑ k∈s, ‖v j+v k‖^2)=_
    unfold C53Slack.x at he
    linarith only [he]
  have hb : (∑ k∈s, ‖v j+v k‖^2)≤∑ _k∈s, (1:ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    have hjk : j≠k := by
      have hk' : k∈(Finset.univ : Finset (Fin 5)).erase j :=
        Finset.mem_of_mem_erase hk
      exact Ne.symm (Finset.ne_of_mem_erase hk')
    have h := hv.2.2 j k hjk
    nlinarith [norm_nonneg (v j+v k),mul_nonneg (sub_nonneg.mpr h)
      (show 0≤1+‖v j+v k‖ by positivity)]
  rw [hx] at hb
  norm_num [Finset.sum_const,hs,nsmul_eq_mul] at hb
  let t := (Finset.univ : Finset (Fin 5)).erase i
  have ht : t.card=4 := by simp [t]
  have hL := Finset.sum_erase_add (Finset.univ : Finset (Fin 5))
    (fun k => ‖v k‖) (Finset.mem_univ i)
  have hX := Finset.sum_erase_add (Finset.univ : Finset (Fin 5))
    (fun k => ‖v k‖^2) (Finset.mem_univ i)
  simp only [hi,norm_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero] at hL hX
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℝ)) (fun k => ‖v k‖)
  have hcs' : (lengthSum v)^2≤4*C53Slack.Xsum v := by
    norm_num [Finset.sum_const,ht,nsmul_eq_mul] at hcs
    change (∑ k∈t, ‖v k‖)^2≤4*(∑ k∈t, ‖v k‖^2) at hcs
    rw [show (∑ k∈t, ‖v k‖)=lengthSum v from hL,
      show (∑ k∈t, ‖v k‖^2)=C53Slack.Xsum v from hX] at hcs
    exact hcs
  linarith only [hcs',hb]

/-- Every actual global maximizer has positive singleton lengths. -/
theorem positive_at_maximum (v : Tuple E3)
    (hm : C53.maximizes lengthSum zeroBody v) : ∀ i, 0<‖v i‖ := by
  intro i
  by_contra! h
  have hz : v i=0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  have hb := zero_component_bound v hm.1 i hz
  have ht := actual_threshold v hm
  nlinarith [sq_nonneg (lengthSum v-(731/200:ℝ))]

#print axioms zero_component_bound
#print axioms positive_at_maximum
#print axioms norm_sq_embed
#print axioms family_feasible
#print axioms family_length
#print axioms actual_threshold
end C53FeasibleFamily
