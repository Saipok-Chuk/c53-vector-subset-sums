import C53Target
import C53FeasibleFamily
import C53Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! The normalization equivalence in Lemma 1 and Theorem 2.
This proves the transfer of a genuine maximum on K to the original
all-subsets problem, without asserting the still-missing global maximum.
It also identifies the already-constructed feasible family with the
literal coordinates in the target statement. -/
open scoped BigOperators
noncomputable section
namespace C53Normalize
open C53Reduction C53Existence C53Target C53FeasibleFamily

abbrev V := Tuple E3

def scale (c : ℝ) (v : V) : V := fun i => c • v i

@[simp] theorem scale_apply (c : ℝ) (v : V) (i : Fin 5) : scale c v i = c • v i := rfl

 theorem scale_scale (a b : ℝ) (v : V) : scale a (scale b v) = scale (a*b) v := by
  funext i
  simp [scale,smul_smul]

@[simp] theorem scale_one (v : V) : scale 1 v=v := by funext i; simp [scale]

 theorem length_scale (c : ℝ) (v : V) (hc : 0≤c) : lengthSum (scale c v)=c*lengthSum v := by
  simp [lengthSum,scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,Finset.mul_sum]

 theorem subset_scale (c : ℝ) (v : V) (s : Finset (Fin 5)) :
    subsetSum (scale c v) s = c • subsetSum v s := by
  simp [subsetSum,scale,Finset.smul_sum]

 theorem norm_subset_le_P (v : V) (s : Finset (Fin 5)) : ‖subsetSum v s‖≤P v := by
  unfold P
  exact Finset.le_sup' (fun t : Finset (Fin 5) => ‖subsetSum v t‖) (Finset.mem_univ s)

 theorem P_le_iff (v : V) (a : ℝ) : P v≤a ↔ ∀ s : Finset (Fin 5), ‖subsetSum v s‖≤a := by
  unfold P
  simpa only [Finset.mem_univ,true_implies] using
    (Finset.sup'_le_iff (s := (Finset.univ : Finset (Finset (Fin 5)))) Finset.univ_nonempty
      (fun t => ‖subsetSum v t‖) (a := a))

 theorem P_attained (v : V) : ∃ s : Finset (Fin 5), P v=‖subsetSum v s‖ := by
  unfold P
  obtain ⟨s,_,hs⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Finset (Fin 5))))
    Finset.univ_nonempty (fun t => ‖subsetSum v t‖)
  exact ⟨s,hs⟩

 theorem P_scale (c : ℝ) (v : V) (hc : 0≤c) : P (scale c v)=c*P v := by
  have hnorm (s : Finset (Fin 5)) : ‖subsetSum (scale c v) s‖=c*‖subsetSum v s‖ := by
    rw [subset_scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  apply le_antisymm
  · apply (P_le_iff _ _).2
    intro s
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (norm_subset_le_P v s) hc
  · obtain ⟨s,hs⟩ := P_attained v
    rw [hs,← hnorm]
    exact norm_subset_le_P _ _

 theorem singleton_le_P (v : V) (i : Fin 5) : ‖v i‖≤P v := by
  simpa [subsetSum] using norm_subset_le_P v {i}

 theorem length_le_five_P (v : V) : lengthSum v≤5*P v := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5)))
    (fun i _ => singleton_le_P v i)
  simpa [lengthSum,Finset.sum_const,nsmul_eq_mul] using h

 theorem P_pos_of_length_pos (v : V) (h : 0<lengthSum v) : 0<P v := by
  linarith [length_le_five_P v]

 theorem normalized_P_pos (v : V) (h : lengthSum v=1) : 0<P v :=
  P_pos_of_length_pos v (by rw [h]; norm_num)

 theorem full_iff_P (v : V) : v∈fullBody ↔ P v≤1 := by
  exact (P_le_iff v 1).symm

 theorem length_nonneg (v : V) : 0≤lengthSum v := by
  unfold lengthSum
  exact Finset.sum_nonneg (fun i _ => norm_nonneg (v i))

 theorem scale_to_body (v : V) (h : 0<lengthSum v) :
    scale (1/P v) v∈fullBody ∧ lengthSum (scale (1/P v) v)=lengthSum v/P v := by
  have hp := P_pos_of_length_pos v h
  have hc : 0≤1/P v := by positivity
  constructor
  · apply (full_iff_P _).2
    rw [P_scale _ _ hc]
    field_simp [hp.ne'] <;> exact le_rfl
  · rw [length_scale _ _ hc]
    ring

 theorem scale_to_normalized (v : V) (h : 0<lengthSum v) :
    lengthSum (scale (1/lengthSum v) v)=1 ∧
    P (scale (1/lengthSum v) v)=P v/lengthSum v := by
  have hc : 0≤1/lengthSum v := by positivity
  constructor
  · rw [length_scale _ _ hc]
    field_simp [h.ne']
  · rw [P_scale _ _ hc]
    ring

 theorem max_positive (u : V) (hm : C53.maximizes lengthSum zeroBody u) : 0<lengthSum u := by
  linarith [actual_threshold u hm]

/-- Every maximum on K saturates P=1, by actual rescaling. -/
 theorem max_P_one (u : V) (hm : C53.maximizes lengthSum zeroBody u) : P u=1 := by
  have hf := zero_maximum_full u hm
  have hp := max_positive u hm
  have hP := P_pos_of_length_pos u hp
  have hle := (full_iff_P u).1 hf.1
  obtain ⟨hb,hL⟩ := scale_to_body u hp
  have hmax := hf.2 _ hb
  rw [hL] at hmax
  have hmul := (div_le_iff₀ hP).1 hmax
  by_contra hn
  have hs : P u<1 := lt_of_le_of_ne hle hn
  have ht := mul_pos hp (sub_pos.mpr hs)
  nlinarith only [hmul,ht]

/-- Exact reciprocal value, assuming only an actual maximizer on K. -/
 theorem exactValue_of_maximum (u : V) (hm : C53.maximizes lengthSum zeroBody u) :
    exactValue (1/lengthSum u) := by
  have hp := max_positive u hm
  have hf := zero_maximum_full u hm
  obtain ⟨hL,hP⟩ := scale_to_normalized u hp
  refine ⟨⟨scale (1/lengthSum u) u,hL,by simpa [max_P_one u hm] using hP⟩,?_⟩
  intro v hv
  have hvp : 0<lengthSum v := by rw [hv]; norm_num
  obtain ⟨hb,hlen⟩ := scale_to_body v hvp
  have h := hf.2 _ hb
  rw [hlen,hv] at h
  have hP' := normalized_P_pos v hv
  exact (div_le_iff₀ hp).2 (by
    have h' := (div_le_iff₀ hP').1 h
    simpa only [mul_comm] using h')

/-- The forward normalization map sends minimizers to actual zero-body
maximizers. No assertion about the equality orbit is used. -/
 theorem minimizer_to_maximum (v : V) (hv : normalizedMinimizer v) :
    C53.maximizes lengthSum zeroBody (scale (1/P v) v) := by
  have hp := normalized_P_pos v hv.1
  have hlen : 0<lengthSum v := by rw [hv.1]; norm_num
  obtain ⟨hb,hL⟩ := scale_to_body v hlen
  have hm : C53.maximizes lengthSum fullBody (scale (1/P v) v) := by
    refine ⟨hb,?_⟩
    intro w hw
    rw [hL,hv.1]
    by_cases hpos : 0<lengthSum w
    · obtain ⟨hn,hPn⟩ := scale_to_normalized w hpos
      have h := hv.2 _ hn
      rw [hPn] at h
      have hmul := (le_div_iff₀ hpos).1 h
      have hP := (full_iff_P w).1 hw
      apply (le_div_iff₀ hp).2
      linarith only [hmul,hP]
    · exact (le_of_not_gt hpos).trans (by positivity)
  exact full_maximum_in_zero_body _ hm

 theorem maximum_to_minimizer (u : V) (hu : C53.maximizes lengthSum zeroBody u) :
    normalizedMinimizer (scale (1/lengthSum u) u) := by
  obtain ⟨hn,hP⟩ := scale_to_normalized u (max_positive u hu)
  refine ⟨hn,?_⟩
  intro v hv
  rw [hP,max_P_one u hu]
  exact (exactValue_of_maximum u hu).2 v hv

 theorem family_eq_U (r : ℝ) (hr : 0≤r) (hr' : r≤1) : family r=U r := by
  have hs : Real.sqrt (12*r)=2*Real.sqrt (3*r) := by
    have hfour : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.sqrt_sq_eq_abs] <;> norm_num
    rw [show 12*r=4*(3*r) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤4), hfour]
  have hd : Real.sqrt (3+r)≠0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hs' : Real.sqrt (3*r/(3+r))=Real.sqrt (3*r)/Real.sqrt (3+r) :=
    Real.sqrt_div (by positivity : 0 ≤ 3*r) (3+r)
  have hh := congrArg (fun x : ℝ => Real.sqrt (1-r)*x) (Real.sq_sqrt (show 0≤3+r by linarith))
  funext i
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [family,coeff,embed,U,C53.u0,C53.u1,C53.u2,C53.u3,C53.u4,hs,hs',hd] <;>
    field_simp [hd] <;> ring_nf <;> nlinarith only [hh]

 theorem U_feasible (r : ℝ) (hr : 0≤r) (hr' : r≤1) : U r∈zeroBody := by
  rw [← family_eq_U r hr hr']
  exact family_feasible r hr hr'

 theorem U_length (r : ℝ) (hr : 0≤r) (hr' : r≤1) : lengthSum (U r)=C53Scalar.psi r := by
  rw [← family_eq_U r hr hr']
  exact family_length r hr hr'

/-- The family alone gives the sharp candidate as an upper bound on the
minimum, regardless of whether the global graph exclusion is proved. -/
 theorem U_P_one (r : ℝ) (hr : 0≤r) (hr' : r≤1) : P (U r)=1 := by
  apply le_antisymm ((full_iff_P _).1 (zero_body_subset_full (U_feasible r hr hr')))
  have h3 : ‖U r 3‖=1 := by
    have h : ‖U r 3‖^2=1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      norm_num [U,Fin.sum_univ_succ,Fin.sum_univ_zero]
    nlinarith [norm_nonneg (U r 3)]
  rw [← h3]
  exact singleton_le_P _ 3

 theorem psi_pos (r : ℝ) : 0<C53Scalar.psi r := by
  unfold C53Scalar.psi
  linarith [Real.sqrt_nonneg r, Real.sqrt_nonneg (1-r), Real.sqrt_nonneg (C53Scalar.f r)]

 theorem candidate_upper_bound (r : ℝ) (hr : 0≤r) (hr' : r≤1) :
    ∃ v : V, lengthSum v=1 ∧ P v=1/C53Scalar.psi r := by
  have hp : 0<lengthSum (U r) := by rw [U_length r hr hr']; exact psi_pos r
  obtain ⟨hn,hP⟩ := scale_to_normalized (U r) hp
  exact ⟨scale (1/lengthSum (U r)) (U r),hn,by simpa [U_P_one r hr hr',U_length r hr hr'] using hP⟩

#print axioms exactValue_of_maximum
#print axioms minimizer_to_maximum
#print axioms maximum_to_minimizer
#print axioms family_eq_U
#print axioms candidate_upper_bound
end C53Normalize
