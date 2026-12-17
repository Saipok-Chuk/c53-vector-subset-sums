import C53ActualGram
import C53PlaneRank
import C53ForbiddenGraphs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Paper Lemmas 8–11. Discharge the rank and centered-kernel inputs of the
previous stress and Gram bridges. All assertions refer to the actual tuple. -/
open scoped BigOperators Matrix
noncomputable section
namespace C53KernelClosure
open C53Reduction C53Existence C53RankBridge C53StressInputs
open C53SecondOrder C53KKT C53KKTGram C53ActualGram C53ForbiddenGraphs

/-- The coordinate matrix of an actual maximizer is surjective. -/
theorem coordinate_surjective (v : Tuple E3)
    (hm : C53.maximizes lengthSum zeroBody v) :
    Function.Surjective (coordMatrix v).mulVec := by
  let f := (coordMatrix v).mulVecLin
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  have hspan := C53PlaneRank.span_at_maximum v hm
  have hle : Submodule.span ℝ (Set.range v) ≤ f.range.comap e.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change e (v i) ∈ f.range
    change e (v i) ∈ (coordMatrix v).mulVecLin.range
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨i,rfl⟩
  rw [hspan] at hle
  intro y
  have hy : e.symm y ∈ f.range.comap e.toLinearMap := hle (Submodule.mem_top)
  change e (e.symm y) ∈ f.range at hy
  rw [e.apply_symm_apply] at hy
  obtain ⟨x,hx⟩ := hy
  exact ⟨x,hx⟩

private def sumOnKer (f : (I → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) : f.ker →ₗ[ℝ] ℝ where
  toFun x := ∑ i : I, x.val i
  map_add' x y := by
    change (∑ i : I, (x.val i+y.val i)) = _
    rw [Finset.sum_add_distrib]
  map_smul' a x := by
    change (∑ i : I, a*x.val i) = a*(∑ i : I, x.val i)
    rw [Finset.mul_sum]

/-- A surjective 3×5 matrix annihilating the all-ones vector has a unit
centered kernel vector. Its full kernel is exactly the span of that vector
and the all-ones vector (the reverse inclusion follows from linearity). -/
theorem normalized_kernel (V : V3) (hs : Function.Surjective V.mulVec)
    (h1 : V *ᵥ ones=0) :
    ∃ l : I → ℝ, KernelSpan V l ∧ (∑ i, l i)=0 ∧
      (∑ i, l i*l i)=1 ∧ V *ᵥ l=0 := by
  let f := V.mulVecLin
  have hs' : Function.Surjective f := hs
  have hf : f.range=⊤ := LinearMap.range_eq_top.mpr hs'
  have hd := f.finrank_range_add_finrank_ker
  rw [hf] at hd
  have hkdim : Module.finrank ℝ f.ker=2 := by
    have hd' : 3+Module.finrank ℝ f.ker=5 := by simpa using hd
    omega
  let g := sumOnKer f
  have gsur : Function.Surjective g := by
    intro r
    have hm : (r/5 : ℝ) • ones ∈ f.ker := by
      change f ((r/5 : ℝ) • ones)=0
      rw [map_smul,show f ones=0 from h1,smul_zero]
    refine ⟨⟨(r/5 : ℝ) • ones,hm⟩,?_⟩
    change (∑ i : I, (r/5)*ones i)=r
    norm_num [ones,Fin.sum_univ_succ] <;> ring
  have gd := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr gsur] at gd
  have hgdim : Module.finrank ℝ g.ker=1 := by
    have gd' : 1+Module.finrank ℝ g.ker=2 := by simpa [hkdim] using gd
    omega
  obtain ⟨u,hu⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := g.ker)).mp
    (by omega : 0 < Module.finrank ℝ g.ker)
  let x : I → ℝ := u.val.val
  have hxk : f x=0 := u.val.property
  have hxsum : (∑ i, x i)=0 := u.property
  have hxne : x≠0 := by
    intro he
    apply hu
    apply Subtype.ext
    apply Subtype.ext
    exact he
  have hi : ∃ i : I, x i≠0 := by
    by_contra! h
    apply hxne
    funext i
    exact h i
  obtain ⟨i,hi⟩ := hi
  have hxpos : 0 < ∑ j : I, (x j)^2 := by
    apply Finset.sum_pos'
    · intro j _; positivity
    · exact ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩
  let s := Real.sqrt (∑ j : I, (x j)^2)
  have hs0 : 0<s := Real.sqrt_pos.2 hxpos
  have hs2 : s^2=∑ j : I, (x j)^2 := Real.sq_sqrt hxpos.le
  let l : I → ℝ := s⁻¹ • x
  have hlk : V *ᵥ l=0 := by
    change f (s⁻¹ • x)=0
    rw [map_smul,hxk,smul_zero]
  have hls : (∑ j, l j)=0 := by
    change (∑ j : I, s⁻¹*x j)=0
    rw [← Finset.mul_sum,hxsum,mul_zero]
  have hln : (∑ j, l j*l j)=1 := by
    have he : (∑ j, l j*l j)=s⁻¹*s⁻¹*(∑ j : I, (x j)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change (s⁻¹*x j)*(s⁻¹*x j)=_
      ring
    rw [he,← hs2]
    field_simp [hs0.ne']
  refine ⟨l,?_,hls,hln,hlk⟩
  intro y hy
  let a : ℝ := (∑ j : I, y j)/5
  let z := y-a • ones
  have hz : z ∈ f.ker := by
    change f (y-a • ones)=0
    rw [map_sub,map_smul,show f y=0 from hy,show f ones=0 from h1,smul_zero,sub_zero]
  have hzg : g (⟨z,hz⟩ : f.ker)=0 := by
    change (∑ j : I, (y j-a*ones j))=0
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    norm_num [ones,a,Fin.sum_univ_succ] <;> ring
  let zk : g.ker := ⟨⟨z,hz⟩,hzg⟩
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' u hu).mp hgdim zk
  have hcz : ∀ j : I, c*x j=z j := by
    intro j
    exact congrArg (fun t : g.ker => t.val.val j) hc
  refine ⟨a,c*s,?_⟩
  intro j
  have he := hcz j
  change c*x j=y j-a*ones j at he
  change y j=a+c*s*(s⁻¹*x j)
  have hsi : s*s⁻¹=1 := mul_inv_cancel₀ hs0.ne'
  calc
    y j = a+c*x j := by simp only [ones,mul_one] at he; linarith only [he]
    _ = a+c*s*(s⁻¹*x j) := by rw [show c*s*(s⁻¹*x j)=c*(s*s⁻¹)*x j by ring,hsi,mul_one]

/-- The entire kernel data required by the existing actual KKT/Gram lemmas,
now from maximality alone. -/
theorem kernel_at_maximum (v : ZeroSum E3)
    (hm : C53.maximizes lengthSum zeroBody v.val) :
    Function.Surjective (coordMatrix v.val).mulVec ∧
      ∃ l : I → ℝ, KernelSpan (coordMatrix v.val) l ∧ (∑ i, l i)=0 ∧
        (∑ i, l i*l i)=1 ∧ coordMatrix v.val *ᵥ l=0 ∧ NoTriple l := by
  have hsur := coordinate_surjective v.val hm
  obtain ⟨l,hker,hl,hn,hkl⟩ := normalized_kernel (coordMatrix v.val) hsur (matrix_zero_sum v)
  have hno := noTriple_of_independent v.val l hm.1.1 hl hn
    (coord_kernel v.val l hkl) (C53Nondegenerate.independent_pair v.val hm)
  exact ⟨hsur,l,hker,hl,hn,hkl,hno⟩

/-- Lemma 9: strict total slack, with no extra kernel input at a maximum. -/
theorem strict_slack_at_maximum (v : ZeroSum E3)
    (hm : C53.maximizes lengthSum zeroBody v.val) : 1<C53Slack.T v.val := by
  obtain ⟨_,l,_,hl,hn,hkl,_⟩ := kernel_at_maximum v hm
  have hnorm : (∑ i : I, (l i)^2)=1 := by simpa [pow_two] using hn
  apply C53SlackStrict.actual_strict_slack v.val l hm.1
    (C53FeasibleFamily.positive_at_maximum v.val hm) hl
  · rw [hnorm]; norm_num
  · exact coord_kernel v.val l hkl

/-- Lemma 11, with a common normalized kernel vector and a Gram test valid
for all symmetric zero-diagonal, zero-row-sum variations. -/
theorem gram_test_at_maximum (v : ZeroSum E3)
    (hm : C53.maximizes lengthSum zeroBody v.val) :
    ∃ l : I → ℝ, (∑ i, l i)=0 ∧ (∑ i, l i*l i)=1 ∧
      coordMatrix v.val *ᵥ l=0 ∧ NoTriple l ∧
      ∀ Δ : M, Δᵀ=Δ → rowsZero Δ → (∀ i, Δ i i=0) →
        (∀ i j, i≠j → ‖v.val i+v.val j‖^2=1 → Δ i j≤0) →
        UniversalZero v Δ → Δ *ᵥ l=0 := by
  obtain ⟨hsur,l,hker,hl,hn,hkl,hno⟩ := kernel_at_maximum v hm
  refine ⟨l,hl,hn,hkl,hno,?_⟩
  intro Δ hΔ hr hd ha hu
  exact gram_variation_test v l Δ hm (C53FeasibleFamily.positive_at_maximum v.val hm)
    hsur hker hl hn hkl hΔ hr hd ha hu

/-- Lemma 10: signed stress for every actual critical KKT multiplier system,
with the same normalized kernel vector, depending only on the maximizer. -/
theorem stress_at_maximum (v : ZeroSum E3)
    (hm : C53.maximizes lengthSum zeroBody v.val) :
    ∃ l : I → ℝ, (∑ i, l i)=0 ∧ (∑ i, l i*l i)=1 ∧
      coordMatrix v.val *ᵥ l=0 ∧ NoTriple l ∧
      ∀ (z : ZeroSum E3) (w : K v z → ℝ), (∀ s, 0≤w s) →
        (∀ y : ZeroSum E3, objFirst A v y=∑ s : K v z, w s*constraintFirst B v s.val y) →
        ∃ τ : ℝ, 0<τ ∧ ∃ η : I → ℝ, ∀ i j,
          Q (χ v z) w i j-D v.val i j=η i+η j-τ*l i*l j := by
  obtain ⟨_,l,hker,hl,hn,hkl,hno⟩ := kernel_at_maximum v hm
  refine ⟨l,hl,hn,hkl,hno,?_⟩
  intro z w hw hs
  exact actual_signed_stress v z w l hm.1 (C53FeasibleFamily.positive_at_maximum v.val hm)
    hker hl hn hkl hw hs

#print axioms coordinate_surjective
#print axioms normalized_kernel
#print axioms kernel_at_maximum
#print axioms strict_slack_at_maximum
#print axioms gram_test_at_maximum
#print axioms stress_at_maximum
end C53KernelClosure
