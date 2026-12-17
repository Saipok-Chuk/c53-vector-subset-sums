import C53Nondegenerate
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases

/-! A finite-direction replacement for the integration in Lemma 8.
Three equally spaced axes suffice to get F ≤ 2√3 on a plane, already
strictly below the feasible comparison value. -/
open scoped BigOperators
noncomputable section
namespace C53PlaneRank
open C53Reduction C53Existence C53FeasibleFamily

private theorem three_directions (x y n : ℝ) (hn : 0≤n) (he : n^2=x^2+y^2) :
    Real.sqrt 3*n ≤ |x|+|(x+Real.sqrt 3*y)/2|+|(-x+Real.sqrt 3*y)/2| := by
  let a := (x+Real.sqrt 3*y)/2
  let b := (-x+Real.sqrt 3*y)/2
  let S := |x|+|a|+|b|
  have h3 : 0<Real.sqrt (3:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have h3sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have hsum := abs_add_le a b
  have hdiff := abs_add_le a (-b)
  rw [show a+b=Real.sqrt 3*y by dsimp [a,b]; ring,abs_mul,abs_of_pos h3] at hsum
  rw [show a+ -b=x by dsimp [a,b]; ring,abs_neg] at hdiff
  have hS1 : 2*|x|≤S := by dsimp [S]; linarith
  have hS2 : |x|+Real.sqrt 3*|y|≤S := by dsimp [S]; linarith
  have hs : 0≤S := by dsimp [S]; positivity
  have hx2 : |x|^2=x^2 := sq_abs x
  have hy2 : |y|^2=y^2 := sq_abs y
  have hB : (Real.sqrt 3*|y|)^2=3*y^2 := by rw [mul_pow,h3sq,hy2]
  have hN : (Real.sqrt 3*n)^2=3*(x^2+y^2) := by rw [mul_pow,h3sq,he]
  have hSsq : 3*(x^2+y^2)≤S^2 := by
    rcases le_total (Real.sqrt 3*|y|) |x| with h|h
    · have hh := mul_nonneg (sub_nonneg.mpr h) (show 0≤|x|+Real.sqrt 3*|y| by positivity)
      have hh' := mul_nonneg (sub_nonneg.mpr hS1) (show 0≤S+2*|x| by positivity)
      nlinarith only [hh,hh',hx2,hB]
    · have hh := mul_nonneg (sub_nonneg.mpr h) (abs_nonneg x)
      have hh' := mul_nonneg (sub_nonneg.mpr hS2) (show 0≤S+(|x|+Real.sqrt 3*|y|) by positivity)
      nlinarith only [hh,hh',hx2,hB]
  change Real.sqrt 3*n≤S
  by_contra! h
  have hh := mul_pos (sub_pos.mpr h) (show 0<Real.sqrt 3*n+S by
    have hnn : 0≤Real.sqrt 3*n := mul_nonneg h3.le hn
    linarith)
  nlinarith only [hh,hN,hSsq]

 theorem sum_abs_inner_le_two {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Tuple E) (hv : v∈zeroBody) (e : E) (he : ‖e‖=1) :
    ∑ i, |inner ℝ e (v i)| ≤ 2 := by
  classical
  let s : Finset (Fin 5) := Finset.univ.filter (fun i => 0 ≤ inner ℝ e (v i))
  have ht : ∑ i, inner ℝ e (v i)=0 := by rw [← inner_sum,← total,hv.1,inner_zero_right]
  have hsum : ∑ i, |inner ℝ e (v i)| = 2*inner ℝ e (subsetSum v s) := by
    have heach (i : Fin 5) : |inner ℝ e (v i)| =
        2*(if 0 ≤ inner ℝ e (v i) then inner ℝ e (v i) else 0)-inner ℝ e (v i) := by
      split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    simp only [heach,Finset.sum_sub_distrib,← Finset.mul_sum,ht,sub_zero]
    rw [← Finset.sum_filter]
    simp [s,subsetSum,inner_sum]
  have hs : ‖subsetSum v s‖≤1 := (zero_body_subset_full hv) s
  have hi := real_inner_le_norm e (subsetSum v s)
  rw [he,one_mul] at hi
  rw [hsum]
  linarith

 theorem plane_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Tuple E) (hv : v∈zeroBody) (b : OrthonormalBasis (Fin 2) ℝ E) :
    Real.sqrt 3*lengthSum v≤6 := by
  let e₁ := b 0
  let e₂ := b 1
  let p := (1/2:ℝ) • e₁ + (Real.sqrt 3/2) • e₂
  let q := (-1/2:ℝ) • e₁ + (Real.sqrt 3/2) • e₂
  have h1 : ‖e₁‖=1 := b.norm_eq_one 0
  have h2 : ‖e₂‖=1 := b.norm_eq_one 1
  have h12 : inner ℝ e₁ e₂=0 := b.inner_eq_zero (by decide)
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have hd (t : ℝ) (ht : t^2=1/4) : ‖t • e₁+(Real.sqrt 3/2) • e₂‖=1 := by
    have h : ‖t • e₁+(Real.sqrt 3/2) • e₂‖^2=1 := by
      rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,h12]
      simp only [norm_smul,Real.norm_eq_abs,h1,h2,mul_one,mul_zero,zero_mul,add_zero]
      norm_num [sq_abs,div_pow,h3,ht]
    have hh := congrArg Real.sqrt h
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_one] using hh
  have hp : ‖p‖=1 := hd _ (by norm_num)
  have hq : ‖q‖=1 := hd _ (by norm_num)
  have hi (i : Fin 5) : Real.sqrt 3*‖v i‖≤
      |inner ℝ e₁ (v i)|+|inner ℝ p (v i)|+|inner ℝ q (v i)| := by
    have he := b.sum_sq_inner_right (v i)
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at he
    have he' : ‖v i‖^2=(inner ℝ e₁ (v i))^2+(inner ℝ e₂ (v i))^2 := he.symm
    have ht := three_directions _ _ _ (norm_nonneg (v i)) he'
    have hp' : inner ℝ p (v i)=(inner ℝ e₁ (v i)+Real.sqrt 3*inner ℝ e₂ (v i))/2 := by
      simp [p,inner_add_left,real_inner_smul_left]; ring
    have hq' : inner ℝ q (v i)=(-inner ℝ e₁ (v i)+Real.sqrt 3*inner ℝ e₂ (v i))/2 := by
      simp [q,inner_add_left,real_inner_smul_left]; ring
    rw [hp',hq']; exact ht
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) (fun i _ => hi i)
  rw [← Finset.mul_sum,← lengthSum,Finset.sum_add_distrib,Finset.sum_add_distrib] at hh
  linarith only [hh,sum_abs_inner_le_two v hv e₁ h1,sum_abs_inner_le_two v hv p hp,sum_abs_inner_le_two v hv q hq]

 theorem span_at_maximum (v : Tuple E3) (hm : C53.maximizes lengthSum zeroBody v) :
    Submodule.span ℝ (Set.range v)=⊤ := by
  classical
  let W := Submodule.span ℝ (Set.range v)
  let w : Tuple W := fun i => ⟨v i,Submodule.subset_span ⟨i,rfl⟩⟩
  have hw : w∈zeroBody := by
    refine ⟨?_,?_,?_⟩
    · apply Subtype.ext
      simpa [total,w] using hm.1.1
    · intro i; exact hm.1.2.1 i
    · intro i j hij; exact hm.1.2.2 i j hij
  let f : Fin 2 → W := ![w 0,w 1]
  have hf : LinearIndependent ℝ f := by
    rw [linearIndependent_fin2]
    constructor
    · intro h
      have he : v 1=0 := by simpa [f,w] using congrArg (fun x : W => (x:E3)) h
      exact (norm_pos_iff.mp (positive_at_maximum v hm 1)) he
    · intro a h
      have he : a • v 1=v 0 := by simpa [f,w] using congrArg (fun x : W => (x:E3)) h
      have hr : (-1:ℝ) • v 0+a • v 1=0 := by rw [he]; simp
      have hz := (C53Nondegenerate.independent_pair v hm 0 1 (by decide) (-1) a hr).1
      norm_num at hz
  have hlow : 2≤Module.finrank ℝ W := by simpa using hf.fintype_card_le_finrank
  have hhigh : Module.finrank ℝ W≤3 := by simpa using W.finrank_le
  by_contra hnot
  have hd : Module.finrank ℝ W=2 := by
    have hneq : Module.finrank ℝ W≠3 := by
      intro h
      apply hnot
      apply Submodule.eq_top_of_finrank_eq
      simpa using h
    omega
  let b : OrthonormalBasis (Fin 2) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hd)
  have hb := plane_bound w hw b
  have hlen : lengthSum w=lengthSum v := rfl
  rw [hlen] at hb
  have ht := actual_threshold v hm
  have hs : (17/10:ℝ)<Real.sqrt 3 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    by_contra! hn
    have hh := mul_nonneg (sub_nonneg.mpr hn) (show 0≤(17/10:ℝ)+Real.sqrt 3 by positivity)
    nlinarith only [h,hh]
  have hprod := mul_pos (sub_pos.mpr hs) (sub_pos.mpr ht)
  have hprod1 := mul_pos (sub_pos.mpr hs) (by norm_num : (0:ℝ)<731/200)
  have hprod2 := mul_pos (sub_pos.mpr ht) (by norm_num : (0:ℝ)<17/10)
  nlinarith only [hb,hprod,hprod1,hprod2]

#print axioms plane_bound
#print axioms span_at_maximum
end C53PlaneRank
