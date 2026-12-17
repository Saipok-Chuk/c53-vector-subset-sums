import C53Scalar

/-! Scalar consequences of the stress and Gram-variation tests in Lemmas
10–12. These lemmas do not assert that such a stress exists at a maximum.
All stresses here are normalized by the positive coefficient τ. -/
namespace C53Stress

/-- If opposite coordinates coincide on a four-cycle, the inactive-edge
stress equations and nonnegative diagonal-pair multipliers force them all equal. -/
theorem four_cycle_equal (a b e0 e1 e2 e3 : ℝ)
    (h01 : e0+e1=a*b) (h12 : e1+e2=a*b)
    (h23 : e2+e3=a*b) (h30 : e3+e0=a*b)
    (h02 : 0 ≤ e0+e2-a^2) (h13 : 0 ≤ e1+e3-b^2) : a=b := by
  by_contra h
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  nlinarith only [h01,h12,h23,h30,h02,h13,hp]

/-- The two noncentral rows of the alternating bowtie variation. -/
theorem bowtie_equal (a b c : ℝ) (h1 : a-c=0) (h2 : a-b=0) :
    a=b ∧ b=c := by constructor <;> linarith

private theorem next_nonneg (a b : ℝ) (ha : 0<a) (hab : 0≤a*b) : 0≤b := by
  by_contra! hb
  exact (not_lt_of_ge hab) (mul_neg_of_pos_of_neg ha hb)

/-- A cyclic sequence with adjacent products nonnegative and no two
zeros at distance two cannot have sum zero and a positive entry. -/
private theorem positive_first_impossible (a b c d e : ℝ)
    (ha : 0<a) (hs : a+b+c+d+e=0)
    (hab : 0≤a*b) (hbc : 0≤b*c) (hcd : 0≤c*d)
    (hde : 0≤d*e) (hea : 0≤e*a)
    (hac : ¬ (a=0 ∧ c=0)) (hbd : ¬ (b=0 ∧ d=0))
    (hce : ¬ (c=0 ∧ e=0)) (hda : ¬ (d=0 ∧ a=0))
    (heb : ¬ (e=0 ∧ b=0)) : False := by
  have hb := next_nonneg a b ha hab
  have he := next_nonneg a e ha (by simpa [mul_comm] using hea)
  by_cases hb0 : b=0
  · have he0 : e≠0 := fun h => heb ⟨h,hb0⟩
    have hepos : 0<e := lt_of_le_of_ne he (Ne.symm he0)
    have hd := next_nonneg e d hepos (by simpa [mul_comm] using hde)
    have hd0 : d≠0 := fun h => hbd ⟨hb0,h⟩
    have hdpos : 0<d := lt_of_le_of_ne hd (Ne.symm hd0)
    have hc := next_nonneg d c hdpos (by simpa [mul_comm] using hcd)
    linarith
  · have hbpos : 0<b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hc := next_nonneg b c hbpos hbc
    by_cases he0 : e=0
    · have hc0 : c≠0 := fun h => hce ⟨h,he0⟩
      have hcpos : 0<c := lt_of_le_of_ne hc (Ne.symm hc0)
      have hd := next_nonneg c d hcpos hcd
      linarith
    · have hepos : 0<e := lt_of_le_of_ne he (Ne.symm he0)
      have hd := next_nonneg e d hepos (by simpa [mul_comm] using hde)
      linarith

/-- The sign argument in the pure five-cycle exclusion, with the exact
zero restrictions derived from no-three-equal kernel coordinates. -/
theorem five_cycle_sign_contradiction (a b c d e : ℝ)
    (hs : a+b+c+d+e=0)
    (hab : 0≤a*b) (hbc : 0≤b*c) (hcd : 0≤c*d)
    (hde : 0≤d*e) (hea : 0≤e*a)
    (hac : ¬ (a=0 ∧ c=0)) (hbd : ¬ (b=0 ∧ d=0))
    (hce : ¬ (c=0 ∧ e=0)) (hda : ¬ (d=0 ∧ a=0))
    (heb : ¬ (e=0 ∧ b=0)) : False := by
  by_cases ha : 0<a
  · exact positive_first_impossible a b c d e ha hs hab hbc hcd hde hea hac hbd hce hda heb
  by_cases hb : 0<b
  · exact positive_first_impossible b c d e a hb (by linarith) hbc hcd hde hea hab hbd hce hda heb hac
  by_cases hc : 0<c
  · exact positive_first_impossible c d e a b hc (by linarith) hcd hde hea hab hbc hce hda heb hac hbd
  by_cases hd : 0<d
  · exact positive_first_impossible d e a b c hd (by linarith) hde hea hab hbc hcd hda heb hac hbd hce
  by_cases he : 0<e
  · exact positive_first_impossible e a b c d he (by linarith) hea hab hbc hcd hde heb hac hbd hce hda
  have ha' := le_of_not_gt ha
  have hb' := le_of_not_gt hb
  have hc' := le_of_not_gt hc
  have hd' := le_of_not_gt hd
  have he' := le_of_not_gt he
  exact hac ⟨by linarith, by linarith⟩

/-- The normalized five-cycle stress equations imply the five sign-product
conditions. The final five assumptions express the relevant no-three-equal
conditions on the kernel coordinates, not the desired contradiction. -/
theorem five_cycle_stress_impossible (a b c d e h0 h1 h2 h3 h4 : ℝ)
    (h01 : h0+h1=a*b) (h12 : h1+h2=b*c) (h23 : h2+h3=c*d)
    (h34 : h3+h4=d*e) (h40 : h4+h0=e*a)
    (h02 : 0≤h0+h2-a*c) (h13 : 0≤h1+h3-b*d)
    (h24 : 0≤h2+h4-c*e) (h30 : 0≤h3+h0-d*a)
    (h41 : 0≤h4+h1-e*b)
    (n0 : ¬ (a=c ∧ c=e)) (n1 : ¬ (b=d ∧ d=a))
    (n2 : ¬ (c=e ∧ e=b)) (n3 : ¬ (d=a ∧ a=c))
    (n4 : ¬ (e=b ∧ b=d)) : False := by
  apply five_cycle_sign_contradiction (a-c) (b-d) (c-e) (d-a) (e-b)
  · ring
  · nlinarith only [h01,h12,h23,h34,h40,h30]
  · nlinarith only [h01,h12,h23,h34,h40,h41]
  · nlinarith only [h01,h12,h23,h34,h40,h02]
  · nlinarith only [h01,h12,h23,h34,h40,h13]
  · nlinarith only [h01,h12,h23,h34,h40,h24]
  · rintro ⟨ha,hc⟩; exact n0 ⟨by linarith,by linarith⟩
  · rintro ⟨hb,hd⟩; exact n1 ⟨by linarith,by linarith⟩
  · rintro ⟨hc,he⟩; exact n2 ⟨by linarith,by linarith⟩
  · rintro ⟨hd,ha⟩; exact n3 ⟨by linarith,by linarith⟩
  · rintro ⟨he,hb⟩; exact n4 ⟨by linarith,by linarith⟩

#print axioms four_cycle_equal
#print axioms five_cycle_sign_contradiction
#print axioms five_cycle_stress_impossible

end C53Stress
