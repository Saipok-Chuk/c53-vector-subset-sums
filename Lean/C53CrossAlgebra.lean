import C53Scalar
import Mathlib.Tactic.FieldSimp

/-! Algebraic parts of Lemmas 5–7, including the radial optimization on
its full admissible interval. The geometric construction of the scalar
representation and the variation of the ordered triple are separate. -/
noncomputable section
namespace C53CrossAlgebra

/-- The planar Gram determinant in Lemma 5, expanded without any matrix API. -/
theorem gram_determinant (A B C : ℝ) :
    4*(1 + 2*((A-2)/2)*((B-2)/2)*((C-2)/2)
       - ((A-2)/2)^2 - ((B-2)/2)^2 - ((C-2)/2)^2) =
      A*B*C-(A+B+C-4)^2 := by ring

/-- The sign of the square root is fixed by the singleton bound. -/
theorem gram_relation (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a^2+b^2+c^2 ≤ 4)
    (hg : a^2*b^2*c^2=(a^2+b^2+c^2-4)^2) :
    a^2+b^2+c^2+a*b*c=4 := by
  have hp : 0 < a*b*c := by positivity
  have h := mul_nonneg (show 0 ≤ 4-(a^2+b^2+c^2) by linarith) hp.le
  have hsq : (a*b*c)^2=(4-(a^2+b^2+c^2))^2 := by nlinarith only [hg]
  have hfac : (a*b*c-(4-(a^2+b^2+c^2)))*(a*b*c+(4-(a^2+b^2+c^2)))=0 := by
    nlinarith only [hsq]
  rcases mul_eq_zero.mp hfac with h0|h0 <;> linarith

/-- The larger of the two base constraints is determined by b² versus p. -/
theorem denominator_branch (a b c p : ℝ) (h : a^2+b^2+c^2+p=4) :
    4-2*p-a^2-c^2=b^2-p := by linarith

theorem denominator_gt_one (a b c p : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hp : p < 1) (h : a^2+b^2+c^2+p=4) :
    1 < max (c^2) (4-2*p-a^2) := by
  by_contra! hn
  have hcc : c^2 ≤ 1 := (le_max_left _ _).trans hn
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hbb : b^2 ≤ c^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hbc) (add_nonneg hc hb)]
  have haa : a^2 ≤ b^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg hb ha)]
  linarith

/-- At the crossing b²=p, the two other squared lengths are the roots. -/
theorem crossing_discriminant (a b c p : ℝ)
    (h : a^2+b^2+c^2+p=4) (hb : b^2=p) (hp : 0<p)
    (hprod : a*b*c=p) : (c^2-a^2)^2=4*(1-p)*(4-p) := by
  have hsq : (a*b*c)^2=p^2 := congrArg (fun x : ℝ => x^2) hprod
  have hh : p*(a^2*c^2-p)=0 := by
    calc
      p*(a^2*c^2-p) = a^2*b^2*c^2-p^2 := by rw [← hb]; ring
      _ = 0 := by nlinarith only [hsq]
  have hac : a^2*c^2=p := by
    rcases mul_eq_zero.mp hh with he|he
    · linarith
    · linarith
  have hsum : a^2+c^2=4-2*p := by linarith
  have hsum2 := congrArg (fun x : ℝ => x^2) hsum
  nlinarith only [hsum2,hac]

theorem crossing_bound (p : ℝ) (hp : 0<p) (hp' : p<1) :
    4*(1-p) ≤ 2-p+Real.sqrt ((1-p)*(4-p)) := by
  have hx : 0 ≤ (1-p)*(4-p) := mul_nonneg (by linarith) (by linarith)
  have hs := Real.sq_sqrt hx
  have hn := Real.sqrt_nonneg ((1-p)*(4-p))
  by_cases h : 2/3 ≤ p
  · linarith
  · have hpos : 0 < p*(7-8*p) := mul_pos hp (by linarith)
    by_contra! hh
    have ht : 0 ≤ (2-3*p-Real.sqrt ((1-p)*(4-p)))*(2-3*p+Real.sqrt ((1-p)*(4-p))) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hs,ht,hpos]

def radial (p L ρ : ℝ) : ℝ := 2*Real.sqrt (1-p*ρ^2)+L*ρ

/-- Exact Cauchy–Schwarz deficit: no calculus required. -/
theorem radial_deficit (p L ρ : ℝ) (hp : 0<p) (hρ : p*ρ^2 ≤ 1) :
    p*(4+L^2/p-(radial p L ρ)^2) =
      (L*Real.sqrt (1-p*ρ^2)-2*p*ρ)^2 := by
  have h := Real.sq_sqrt (show 0 ≤ 1-p*ρ^2 by linarith)
  have hmul := congrArg (fun x : ℝ => (4*p+L^2)*x) h
  unfold radial
  rw [show p*(4+L^2/p-(2*Real.sqrt (1-p*ρ^2)+L*ρ)^2) =
      4*p+L^2-p*(2*Real.sqrt (1-p*ρ^2)+L*ρ)^2 by field_simp [ne_of_gt hp] <;> ring]
  nlinarith only [hmul]

theorem radial_upper (p L ρ : ℝ) (hp : 0<p) (hρ : p*ρ^2 ≤ 1) :
    (radial p L ρ)^2 ≤ 4+L^2/p := by
  have h := radial_deficit p L ρ hp hρ
  by_contra! hn
  have hneg := mul_neg_of_pos_of_neg hp (sub_neg.mpr hn)
  linarith only [h,hneg,sq_nonneg (L*Real.sqrt (1-p*ρ^2)-2*p*ρ)]

theorem radial_equality_iff (p L ρ : ℝ) (hp : 0<p) (hL : 0<L)
    (hρ : 0≤ρ) (hρ' : p*ρ^2 ≤ 1) :
    (radial p L ρ)^2 = 4+L^2/p ↔ ρ^2=L^2/(p*(L^2+4*p)) := by
  have h := radial_deficit p L ρ hp hρ'
  have hs := Real.sq_sqrt (show 0 ≤ 1-p*ρ^2 by linarith)
  have hden : 0 < p*(L^2+4*p) := by positivity
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at h
    have hz : L*Real.sqrt (1-p*ρ^2)-2*p*ρ=0 :=
      sq_eq_zero_iff.mp h.symm
    have hsq := congrArg (fun x : ℝ => x^2) (sub_eq_zero.mp hz)
    have hmul := congrArg (fun x : ℝ => L^2*x) hs
    apply (eq_div_iff (ne_of_gt hden)).2
    nlinarith only [hsq,hmul]
  · intro he
    have he' := (eq_div_iff (ne_of_gt hden)).1 he
    have hmul := congrArg (fun x : ℝ => L^2*x) hs
    have hsq : (L*Real.sqrt (1-p*ρ^2))^2=(2*p*ρ)^2 := by
      nlinarith only [he',hmul]
    have hfac : (L*Real.sqrt (1-p*ρ^2)-2*p*ρ)*(L*Real.sqrt (1-p*ρ^2)+2*p*ρ)=0 := by
      nlinarith only [hsq]
    have hleft : 0≤L*Real.sqrt (1-p*ρ^2) := by positivity
    have hright : 0≤2*p*ρ := by positivity
    have hz : L*Real.sqrt (1-p*ρ^2)-2*p*ρ=0 := by
      rcases mul_eq_zero.mp hfac with hh|hh <;> linarith
    rw [hz] at h
    norm_num at h
    by_contra hn
    have hp' : p ≠ 0 := ne_of_gt hp
    have hn' : 4+L^2/p-(radial p L ρ)^2 ≠ 0 := by intro hh; apply hn; linarith
    rcases h with hzero | hzero
    · exact hp' hzero
    · exact hn' hzero

/-- The diagonal parametrization: k=a follows from u=a, using k≤1. -/
theorem diagonal_k (a k : ℝ) (ha : 0<a) (hk : 0<k) (hk1 : k≤1)
    (hak : a≤k) (h : a*(k+1/k-a)=1) : a=k := by
  have hh : a*k^2+a-a^2*k=k := by
    have hm := congrArg (fun x : ℝ => x*k) h
    field_simp [ne_of_gt hk] at hm
    nlinarith only [hm]
  have hf : (a-k)*(1-a*k)=0 := by nlinarith only [hh]
  rcases mul_eq_zero.mp hf with h0|h0
  · linarith
  · have ha1 : a≤1 := hak.trans hk1
    have hprod := mul_nonneg ha.le (sub_nonneg.mpr hk1)
    nlinarith only [h0,hprod,ha1,hk1,hak]

/-- The three rational identities used to substitute H(a,u) in Theorem 1. -/
theorem cross_substitution (a m t u p D : ℝ)
    (hm : m>0) (ht : t-a>0) (ha : 4-a^2>0)
    (h1 : p=a*m) (h2 : m*(t+a)=4-a^2)
    (h3 : D=m*(t-a)) (h4 : u=1/(t-a)) :
    p/D=a*u ∧ m*(t+2)/D=1+(a+2)*u ∧
    a^2/D=a^2*(1+2*a*u)/(4-a^2) := by
  have hmn := ne_of_gt hm
  have htn := ne_of_gt ht
  have han := ne_of_gt ha
  subst p D u
  refine ⟨?_,?_,?_⟩
  · field_simp [hmn,htn] <;> ring
  · field_simp [hmn,htn] <;> ring
  · have hta : t+a ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at h2
      linarith
    rw [← h2]
    field_simp [hmn,htn,hta] <;> ring

#print axioms gram_relation
#print axioms crossing_discriminant
#print axioms radial_upper
#print axioms radial_equality_iff
#print axioms cross_substitution
end C53CrossAlgebra
