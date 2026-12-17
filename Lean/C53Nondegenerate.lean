import C53Normalize
import C53SlackStrict
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! Lemma 8: permutation invariance, no parallel pair and at most two
relabeling, at an actual global maximizer. Unlike the previous
local certificates, these lemmas take only the concrete maximality and
feasibility hypotheses. Rank-three is treated in a separate module. -/
open scoped BigOperators
noncomputable section
namespace C53Nondegenerate
set_option maxHeartbeats 4000000
open C53Reduction C53Existence C53FeasibleFamily

abbrev V := Tuple E3
abbrev I := Fin 5

def relabel (π : Equiv.Perm I) (v : V) : V := fun i => v (π i)

 theorem relabel_total (π : Equiv.Perm I) (v : V) : total (relabel π v)=total v := by
  exact Equiv.sum_comp π v

 theorem relabel_length (π : Equiv.Perm I) (v : V) : lengthSum (relabel π v)=lengthSum v := by
  exact Equiv.sum_comp π (fun i => ‖v i‖)

 theorem relabel_feasible (π : Equiv.Perm I) (v : V) (hv : v∈zeroBody) : relabel π v∈zeroBody := by
  refine ⟨by rw [relabel_total]; exact hv.1,?_,?_⟩
  · intro i; exact hv.2.1 (π i)
  · intro i j hij; exact hv.2.2 (π i) (π j) (fun h => hij (π.injective h))

 theorem relabel_maximum (π : Equiv.Perm I) (v : V) (hv : C53.maximizes lengthSum zeroBody v) :
    C53.maximizes lengthSum zeroBody (relabel π v) := by
  refine ⟨relabel_feasible π v hv.1,?_⟩
  intro w hw
  rw [relabel_length]
  exact hv.2 w hw

 theorem perm_two (i j : I) (h : i≠j) : ∃ π : Equiv.Perm I, π 0=i ∧ π 1=j := by
  classical
  let s := Equiv.swap (0:I) i
  have h0 : s 0=i := by simp [s]
  have hne : s.symm j≠0 := by
    intro hh
    have he := congrArg s hh
    rw [Equiv.apply_symm_apply,h0] at he
    exact h he.symm
  let t := Equiv.swap (1:I) (s.symm j)
  refine ⟨t.trans s,?_,?_⟩
  · change s (t 0)=i
    have ht : t 0=0 := by
      apply Equiv.swap_apply_of_ne_of_ne (by decide : (0:I)≠1) (Ne.symm hne)
    rw [ht,h0]
  · change s (t 1)=j
    simp [t]

private theorem total_five (v : V) : total v=v 0+v 1+v 2+v 3+v 4 := by
  simp only [total,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  abel

private theorem length_five (v : V) : lengthSum v=‖v 0‖+‖v 1‖+‖v 2‖+‖v 3‖+‖v 4‖ := by
  simp only [lengthSum,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change ‖v 0‖+(‖v 1‖+(‖v 2‖+(‖v 3‖+‖v 4‖))) = _
  ring

/-- Merging two parallel vectors of the same orientation preserves the
length objective and every subset bound, via zero-sum complementation. -/
 theorem same_direction_not_maximum (v : V) (hm : C53.maximizes lengthSum zeroBody v)
    (a b : ℝ) (e : E3) (ha : 0≤a) (hb : 0≤b)
    (h0 : v 0=a • e) (h1 : v 1=b • e) : False := by
  let w : V := ![v 0+v 1,0,v 2,v 3,v 4]
  have hz := hm.1.1
  rw [total_five] at hz
  have w0 : w 0=v 0+v 1 := rfl
  have w1 : w 1=0 := rfl
  have w2 : w 2=v 2 := rfl
  have w3 : w 3=v 3 := rfl
  have w4 : w 4=v 4 := rfl
  have h02 : w 0+w 2= -(v 3+v 4) := by
    rw [w0,w2]
    calc
      _ = (v 0+v 1+v 2+v 3+v 4)-(v 3+v 4) := by abel
      _ = _ := by rw [hz]; abel
  have h03 : w 0+w 3= -(v 2+v 4) := by
    rw [w0,w3]
    calc
      _ = (v 0+v 1+v 2+v 3+v 4)-(v 2+v 4) := by abel
      _ = _ := by rw [hz]; abel
  have h04 : w 0+w 4= -(v 2+v 3) := by
    rw [w0,w4]
    calc
      _ = (v 0+v 1+v 2+v 3+v 4)-(v 2+v 3) := by abel
      _ = _ := by rw [hz]; abel
  have hsingle : ∀ i : I, ‖w i‖≤1 := by
    intro i
    fin_cases i
    · exact hm.1.2.2 0 1 (by decide)
    · change ‖w 1‖≤1
      rw [w1,norm_zero]; norm_num
    · exact hm.1.2.1 2
    · exact hm.1.2.1 3
    · exact hm.1.2.1 4
  have hpair (i j : I) (hij : i≠j) : ‖w i+w j‖≤1 := by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · change ‖w 0+w 1‖≤1
      rw [w1,add_zero]
      exact hsingle 0
    · change ‖w 0+w 2‖≤1
      rw [h02,norm_neg]
      exact hm.1.2.2 3 4 (by decide)
    · change ‖w 0+w 3‖≤1
      rw [h03,norm_neg]
      exact hm.1.2.2 2 4 (by decide)
    · change ‖w 0+w 4‖≤1
      rw [h04,norm_neg]
      exact hm.1.2.2 2 3 (by decide)
    · change ‖w 1+w 0‖≤1
      rw [w1,zero_add]
      exact hsingle 0
    · exact False.elim (hij rfl)
    · change ‖w 1+w 2‖≤1
      rw [w1,zero_add]
      exact hsingle 2
    · change ‖w 1+w 3‖≤1
      rw [w1,zero_add]
      exact hsingle 3
    · change ‖w 1+w 4‖≤1
      rw [w1,zero_add]
      exact hsingle 4
    · change ‖w 2+w 0‖≤1
      rw [add_comm, h02,norm_neg]
      exact hm.1.2.2 3 4 (by decide)
    · change ‖w 2+w 1‖≤1
      rw [w1,add_zero]
      exact hsingle 2
    · exact False.elim (hij rfl)
    · change ‖v 2+v 3‖≤1
      exact hm.1.2.2 2 3 (by decide)
    · change ‖v 2+v 4‖≤1
      exact hm.1.2.2 2 4 (by decide)
    · change ‖w 3+w 0‖≤1
      rw [add_comm, h03,norm_neg]
      exact hm.1.2.2 2 4 (by decide)
    · change ‖w 3+w 1‖≤1
      rw [w1,add_zero]
      exact hsingle 3
    · change ‖v 3+v 2‖≤1
      exact hm.1.2.2 3 2 (by decide)
    · exact False.elim (hij rfl)
    · change ‖v 3+v 4‖≤1
      exact hm.1.2.2 3 4 (by decide)
    · change ‖w 4+w 0‖≤1
      rw [add_comm, h04,norm_neg]
      exact hm.1.2.2 2 3 (by decide)
    · change ‖w 4+w 1‖≤1
      rw [w1,add_zero]
      exact hsingle 4
    · change ‖v 4+v 2‖≤1
      exact hm.1.2.2 4 2 (by decide)
    · change ‖v 4+v 3‖≤1
      exact hm.1.2.2 4 3 (by decide)
    · exact False.elim (hij rfl)
  have hw : w∈zeroBody := by
    refine ⟨?_,hsingle,hpair⟩
    rw [total_five,w0,w1,w2,w3,w4,add_zero]
    exact hz
  have hlen : lengthSum w=lengthSum v := by
    rw [length_five w,length_five v,w0,w1,w2,w3,w4,norm_zero,add_zero,h0,h1,← add_smul]
    simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg (add_nonneg ha hb)]
    <;> ring
  have hmax : C53.maximizes lengthSum zeroBody w := by
    refine ⟨hw,?_⟩
    intro q hq
    rw [hlen]
    exact hm.2 q hq
  have hp := positive_at_maximum w hmax 1
  rw [w1,norm_zero] at hp
  exact (lt_irrefl _) hp

/-- For oppositely oriented parallel vectors the objective is at most
sqrt(13). This uses both sets of three pair constraints, so no ordering
assumption on the two positive lengths is required. -/
 theorem opposite_direction_bound (v : V) (hv : v∈zeroBody)
    (a b : ℝ) (e : E3) (ha : 0<a) (hb : 0<b) (he : ‖e‖=1)
    (h0 : v 0=a • e) (h1 : v 1=(-b) • e) : (lengthSum v)^2≤13 := by
  have hz := hv.1
  rw [total_five,h0,h1] at hz
  have hrest : v 2+v 3+v 4=(b-a) • e := by
    calc
      _ = (a • e+(-b) • e+v 2+v 3+v 4)-(a • e+(-b) • e) := by abel
      _ = _ := by rw [hz,← add_smul,zero_sub,← neg_smul]; congr 1; ring
  have hd : inner ℝ e (v 2)+inner ℝ e (v 3)+inner ℝ e (v 4)=b-a := by
    rw [← inner_add_right,← inner_add_right,hrest,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
    ring
  have hs (i j : I) (hij : i≠j) : ‖v i+v j‖^2≤1 := by
    have h := hv.2.2 i j hij
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤1+‖v i+v j‖ by positivity)]
  have hA (j : I) (hj : (0:I)≠j) : a^2+‖v j‖^2+2*a*inner ℝ e (v j)≤1 := by
    have h := hs 0 j hj
    rw [h0,norm_add_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha,he,mul_one] at h
    nlinarith only [h]
  have hB (j : I) (hj : (1:I)≠j) : b^2+‖v j‖^2-2*b*inner ℝ e (v j)≤1 := by
    have h := hs 1 j hj
    rw [h1,norm_add_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hb,he,mul_one] at h
    nlinarith only [h]
  let R := ‖v 2‖^2+‖v 3‖^2+‖v 4‖^2
  have hmA := congrArg (fun t : ℝ => 2*a*t) hd
  have hmB := congrArg (fun t : ℝ => -2*b*t) hd
  have hRA : R≤3-a^2-2*a*b := by
    dsimp [R]
    nlinarith only [hA 2 (by decide),hA 3 (by decide),hA 4 (by decide),hmA]
  have hRB : R≤3-b^2-2*a*b := by
    dsimp [R]
    nlinarith only [hB 2 (by decide),hB 3 (by decide),hB 4 (by decide),hmB]
  have hR : R≤3-3*(a+b)^2/4 := by
    rcases le_total a b with hab|hba
    · have hh := mul_nonneg (sub_nonneg.mpr hab) (show 0≤b+3*a by positivity)
      nlinarith only [hRB,hh]
    · have hh := mul_nonneg (sub_nonneg.mpr hba) (show 0≤a+3*b by positivity)
      nlinarith only [hRA,hh]
  have hL : (‖v 2‖+‖v 3‖+‖v 4‖)^2≤3*R := by
    dsimp [R]
    nlinarith only [sq_nonneg (‖v 2‖-‖v 3‖),sq_nonneg (‖v 2‖-‖v 4‖),sq_nonneg (‖v 3‖-‖v 4‖)]
  rw [length_five,h0,h1]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos ha,abs_neg,abs_of_pos hb,he,mul_one]
  nlinarith only [hR,hL,sq_nonneg (3*(a+b)/2-2*(‖v 2‖+‖v 3‖+‖v 4‖)/3)]

 theorem opposite_direction_not_maximum (v : V) (hm : C53.maximizes lengthSum zeroBody v)
    (a b : ℝ) (e : E3) (ha : 0<a) (hb : 0<b) (he : ‖e‖=1)
    (h0 : v 0=a • e) (h1 : v 1=(-b) • e) : False := by
  have h := opposite_direction_bound v hm.1 a b e ha hb he h0 h1
  have ht := actual_threshold v hm
  nlinarith only [h,ht,sq_nonneg (lengthSum v-(731/200:ℝ))]

/-- Arbitrary distinct columns at a maximum are linearly independent as
an ordered pair, in the exact form required by C53ForbiddenGraphs. -/
 theorem independent_pair (v : V) (hm : C53.maximizes lengthSum zeroBody v) :
    ∀ i j : I, i≠j → ∀ a b : ℝ, a • v i+b • v j=0 → a=0 ∧ b=0 := by
  intro i j hij a b hab
  obtain ⟨π,hπ0,hπ1⟩ := perm_two i j hij
  let w := relabel π v
  have hw := relabel_maximum π v hm
  have h0 : w 0=v i := by simp [w,relabel,hπ0]
  have h1 : w 1=v j := by simp [w,relabel,hπ1]
  have hw0 := positive_at_maximum w hw 0
  have hw1 := positive_at_maximum w hw 1
  have hrel : a • w 0+b • w 1=0 := by rw [h0,h1]; exact hab
  by_cases hb : b=0
  · subst b
    simp only [zero_smul,add_zero] at hrel
    have hne : w 0≠0 := norm_pos_iff.mp hw0
    exact ⟨(smul_eq_zero.mp hrel).resolve_right hne,rfl⟩
  · exfalso
    let c := -a/b
    have hc : w 1=c • w 0 := by
      have hh : b • w 1= -(a • w 0) := by
        exact eq_neg_of_add_eq_zero_right hrel
      calc
        w 1 = b⁻¹ • (b • w 1) := by rw [smul_smul,inv_mul_cancel₀ hb,one_smul]
        _ = c • w 0 := by rw [hh,← neg_smul,smul_smul]; congr 1; dsimp [c]; ring
    have hcn : c≠0 := by
      intro he
      rw [hc,he,zero_smul,norm_zero] at hw1
      exact (lt_irrefl _) hw1
    let e : E3 := (‖w 0‖)⁻¹ • w 0
    have he : ‖e‖=1 := by
      dsimp [e]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw0),inv_mul_cancel₀ hw0.ne']
    have hwe : w 0=‖w 0‖ • e := by
      dsimp [e]; rw [smul_smul,mul_inv_cancel₀ hw0.ne',one_smul]
    have hce : w 1=(c*‖w 0‖) • e := by
      calc
        w 1 = c • w 0 := hc
        _ = c • (‖w 0‖ • e) := congrArg (fun x : E3 => c • x) hwe
        _ = _ := by rw [smul_smul]
    rcases lt_or_gt_of_ne hcn with hcneg|hcpos
    · have hbpos : 0< -c*‖w 0‖ := mul_pos (neg_pos.mpr hcneg) hw0
      apply opposite_direction_not_maximum w hw ‖w 0‖ (-c*‖w 0‖) e hw0 hbpos he hwe
      simpa only [neg_mul,neg_neg] using hce
    · exact same_direction_not_maximum w hw ‖w 0‖ (c*‖w 0‖) e hw0.le (mul_pos hcpos hw0).le hwe hce

#print axioms relabel_maximum
#print axioms same_direction_not_maximum
#print axioms opposite_direction_bound
#print axioms independent_pair
end C53Nondegenerate
