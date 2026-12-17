import C53SingletonStress
import C53GraphEndgame

/-! Exact affine stress terms for the two connected odd-unicyclic graphs.
These remove the algebraic stress identities from the continuous arguments.
The sphere trace and the feasible decreasing-radius arc remain geometric
proof obligations. -/
open scoped BigOperators
noncomputable section
namespace C53TriangleStress
abbrev I := Fin 5

def f (y H : I → ℝ) (i : I) : ℝ := H i+(∑ j,H j)+2*(y i)^2-y i*(∑ j,y j)
private theorem sum5 {A : Type*} [AddCommMonoid A] (g : I → A) :
    (∑ i, g i) = g 0 + (g 1 + (g 2 + (g 3 + g 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;> rfl

/-- Tail: solve the inactive equations and compute all moving stress terms. -/
theorem tail_terms (p s t : ℝ) (H : I → ℝ)
    (h01 : H 0+H 1=0) (h02 : H 0+H 2=0) (h12 : H 1+H 2=p)
    (h03 : H 0+H 3=0) (h34 : H 3+H 4=s*t) :
    let y : I → ℝ := ![0,p,1,-s,-t]
    f y H 1=(p+s)*(p+t) ∧ f y H 2=(1+s)*(1+t) ∧
      f y H 3=(1+s)*(p+s) ∧ f y H 4=t*(1+p+s+t) ∧ H 0+H 4=s*t-p := by
  dsimp only
  simp only [f,sum5]
  norm_num
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith only [h01,h02,h12,h03,h34]

/-- Bull: the five normalized singleton terms and their differences. -/
theorem bull_terms (k u v : ℝ) (H : I → ℝ)
    (h01 : H 0+H 1=0) (h02 : H 0+H 2=0) (h12 : H 1+H 2=k)
    (h03 : H 0+H 3=0) (h14 : H 1+H 4=v) :
    let y : I → ℝ := ![0,1,k,u,v]
    f y H 0=v ∧ f y H 1=1-u ∧ f y H 2=v+k^2-k*(u+v) ∧
      f y H 3=k+v+u^2-u*(1+k+v) ∧ f y H 4=v*(1+v-k-u) := by
  dsimp only
  simp only [f,sum5]
  norm_num
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith only [h01,h02,h12,h03,h14]

theorem bull_differences (k u v : ℝ) (H : I → ℝ)
    (h01 : H 0+H 1=0) (h02 : H 0+H 2=0) (h12 : H 1+H 2=k)
    (h03 : H 0+H 3=0) (h14 : H 1+H 4=v) :
    let y : I → ℝ := ![0,1,k,u,v]
    f y H 0-f y H 3=(u-k)*(1-u)+u*v ∧
      f y H 1-f y H 4=(1-v)*(1-u)-v*(v-k) ∧
      f y H 3-f y H 2=(k-u)*(1-u+v-k) ∧
      f y H 4-f y H 2=(v-k)*(v+k-u) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := bull_terms k u v H h01 h02 h12 h03 h14
  dsimp only at h0 h1 h2 h3 h4 ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [h0,h1,h2,h3,h4]

/-- Strict first sign bounds from the five products and the two actual
length-order consequences, without any sphere/circle hypothesis. -/
theorem bull_inner_signs (k u v : ℝ)
    (hk : 0≤k) (hu : u≤k) (hv : k≤v) (hk1 : k≤1) (hu1 : u<1) (hv0 : 0<v)
    (h03 : 0<(u-k)*(1-u)+u*v)
    (h14 : 0<(1-v)*(1-u)-v*(v-k)) : 0<u ∧ v<1 := by
  constructor
  · by_contra! hn
    have h1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_nonneg.mpr hu1.le)
    have h2 := mul_nonpos_of_nonpos_of_nonneg hn hv0.le
    linarith only [h03,h1,h2]
  · by_contra! hn
    have h1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (sub_nonneg.mpr hu1.le)
    have h2 := mul_nonneg hv0.le (sub_nonneg.mpr hv)
    linarith only [h14,h1,h2]

/-- The leaf variation derivative bound, before substitution of the
normalized stationary expressions. Its coefficients are nonnegative. -/
theorem leaves_derivative_bound (a d b e l1 l2 l3 l4 : ℝ)
    (he : 0<e) (hl3 : 0<l3) (hl4 : 0<l4)
    (h3 : e+b≤l3) (h4 : e-b≤l4) :
    -((1-a/d)/l1+(1+a/d)/l2)/2+((e+b)/l3+(e-b)/l4)/(2*e) ≤
      -((1-a/d)/l1+(1+a/d)/l2)/2+1/e := by
  have h3' : (e+b)/l3≤1 := (div_le_iff₀ hl3).2 (by simpa using h3)
  have h4' : (e-b)/l4≤1 := (div_le_iff₀ hl4).2 (by simpa using h4)
  have hh : ((e+b)/l3+(e-b)/l4)/(2*e)≤1/e := by
    apply (div_le_iff₀ (show 0<2*e by positivity)).2
    rw [show (1/e)*(2*e)=2 by field_simp [he.ne']]
    linarith only [h3',h4']
  linarith only [hh]

#print axioms tail_terms
#print axioms bull_terms
#print axioms bull_inner_signs
#print axioms leaves_derivative_bound
end C53TriangleStress
