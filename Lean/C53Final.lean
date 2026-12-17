import C53Lemma5
import C53Lemma18
import C53RadialClosure
import C53Diagonal
import C53OrbitReconstruction
import C53FinalBridge

/-! The unconditional closure of manuscript Theorems 1 and 2.
The scalar domain, graph exclusions, and orbit reconstruction are reused
without modifying their definitions or their checked statements. -/
open scoped BigOperators
noncomputable section
namespace C53Final
open C53Reduction C53Existence C53Target C53Normalize
open C53GraphLift C53RadialClosure C53CrossAlgebra
abbrev V := Tuple E3
abbrev I := Fin 5

/-- The exact substitution in Theorem 1, at a saturated scalar maximum. -/
theorem saturated_substitution (a b c p ρ : ℝ)
    (hf : feasible a b c p ρ) (hbp : p≤b^2)
    (hsat : ρ^2*denom a c p=1) :
    ∃ u : ℝ, 0≤a ∧ a≤1 ∧ a≤u ∧ u≤1/(2-a) ∧
      radial p (a+b+c) ρ=C53Diagonal.H a u ∧
      (u=a → p=b^2 ∧ denom a c p=c^2 ∧ denom a c p=4-2*p-a^2) := by
  obtain ⟨ha,hab,hbc,hp,hp1,hprod,hs,hρ,hmargin⟩ := hf
  have hb : 0<b := ha.trans_le hab
  have hc : 0<c := hb.trans_le hbc
  let k := b/c
  let t := k+1/k
  let D := denom a c p
  have hk : 0<k := div_pos hb hc
  have hk1 : k≤1 := (div_le_iff₀ hc).2 (by simpa only [one_mul] using hbc)
  have hak : a≤k := by
    change a≤b/c
    apply (le_div_iff₀ hc).2
    by_contra! h
    have hm := mul_lt_mul_of_pos_left h hb
    nlinarith only [hm,hprod,hbp]
  have ha1 : a≤1 := hak.trans hk1
  have ht2 : 2≤t := by
    have he : (t-2)*k=(k-1)^2 := by
      dsimp [t]
      field_simp [hk.ne'] <;> ring
    by_contra! h
    have hn := mul_neg_of_neg_of_pos (sub_neg.mpr h) hk
    linarith only [he,hn,sq_nonneg (k-1)]
  have hta : 0<t-a := by linarith
  let u := 1/(t-a)
  have hu0 : 0<u := div_pos (by norm_num) hta
  have hka : 0≤1-a*k := by
    have hh := mul_le_mul_of_nonneg_left hk1 ha.le
    nlinarith only [hh,ha1]
  have hau : a≤u := by
    change a≤1/(t-a)
    apply (le_div_iff₀ hta).2
    have he : (a*(t-a)-1)*k=-(k-a)*(1-a*k) := by
      dsimp [t]
      field_simp [hk.ne'] <;> ring
    have hn := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hak)) hka
    have hh : (a*(t-a)-1)*k≤0 := by linarith only [he,hn]
    have hh' : a*(t-a)-1≤0 := by
      by_contra! h
      exact (not_lt_of_ge hh) (mul_pos h hk)
    linarith only [hh']
  have hu : u≤1/(2-a) := by
    change 1/(t-a)≤1/(2-a)
    apply (div_le_div_iff₀ hta (show 0<2-a by linarith)).2
    linarith only [ht2]
  have hD0 : 0<D := by
    have h := denominator_gt_one a b c p ha.le hab hbc hp1 hs
    change 1<D at h
    linarith
  have hDbranch : D=4-2*p-a^2 := by
    change max (c^2) (4-2*p-a^2)=4-2*p-a^2
    apply max_eq_right
    linarith only [denominator_branch a b c p hs,hbp]
  have hmt : (b*c)*t=b^2+c^2 := by
    dsimp [t,k]
    field_simp [hb.ne',hc.ne'] <;> ring
  have hpm : p=a*(b*c) := by rw [← hprod]; ring
  have hsum : (b*c)*(t+a)=4-a^2 := by
    calc
      _ = (b*c)*t+a*(b*c) := by ring
      _ = 4-a^2 := by rw [hmt,← hpm]; linarith only [hs]
  have hden : D=(b*c)*(t-a) := by
    rw [hDbranch]
    calc
      _ = b^2+c^2-p := by linarith only [hs]
      _ = (b*c)*(t-a) := by
        rw [mul_sub,hmt,show b*c*a=p by rw [hpm]; ring]
  have h4a : 0<4-a^2 := by
    have h := mul_nonneg (sub_nonneg.mpr ha1) (show 0≤1+a by linarith)
    nlinarith only [h]
  obtain ⟨hsub1,hsub2,hsub3⟩ := cross_substitution a (b*c) t u p D
    (mul_pos hb hc) hta h4a hpm hsum hden rfl
  have hρD : ρ^2*D=1 := hsat
  have hρsq : ρ^2=1/D := (eq_div_iff hD0.ne').2 hρD
  have hP : p*ρ^2=a*u := by rw [hρsq,← hsub1]; ring
  have hmt2 : (b*c)*(t+2)=(b+c)^2 := by
    rw [mul_add,hmt]
    ring
  have hBCsq : ((b+c)*ρ)^2=1+(a+2)*u := by
    calc
      _ = (b+c)^2/D := by rw [mul_pow,hρsq]; ring
      _ = _ := by rw [← hmt2,hsub2]
  have hBC : Real.sqrt (1+(a+2)*u)=(b+c)*ρ := by
    rw [← hBCsq,Real.sqrt_sq (by positivity)]
  have hρsq' : ρ^2=(1+2*a*u)/(4-a^2) := by
    calc
      _ = 1/D := hρsq
      _ = (a^2/D)/a^2 := by field_simp [hD0.ne',ha.ne'] <;> ring
      _ = (a^2*(1+2*a*u)/(4-a^2))/a^2 := by rw [hsub3]
      _ = _ := by field_simp [ha.ne',h4a.ne'] <;> ring
  have hroot : Real.sqrt ((1+2*a*u)/(4-a^2))=ρ := by
    rw [← hρsq',Real.sqrt_sq hρ.le]
  refine ⟨u,ha.le,ha1,hau,hu,?_,?_⟩
  · unfold radial C53Diagonal.H
    rw [hP,hBC,hroot]
    ring
  · intro hue
    have hdiag : a*(k+1/k-a)=1 := by
      have he : a=1/(t-a) := hue.symm
      exact (eq_div_iff hta.ne').1 he
    have hkdiag := diagonal_k a k ha hk hk1 hak hdiag
    have hac : a*c=b := (eq_div_iff hc.ne').1 (show a=b/c from hkdiag)
    have hpbb : p=b^2 := by
      calc
        p = b*(a*c) := by rw [← hprod]; ring
        _ = b^2 := by rw [hac]; ring
    have hD' : D=c^2 := by
      rw [hDbranch]
      linarith only [denominator_branch a b c p hs,hpbb]
    exact ⟨hpbb,hD',hDbranch⟩

/-- The two extra equations of Y are forced at equality, not assumed. -/
theorem cross_maximum_data (r : ℝ) (hr : 0≤r) (hr1 : r≤1)
    (hmax : ∀ s : ℝ, 0≤s → s≤1 → C53Scalar.psi s≤C53Scalar.psi r)
    (huniq : ∀ s : ℝ, 0≤s → s≤1 → C53Scalar.psi s=C53Scalar.psi r → s=r)
    (v : V) (hm : C53.maximizes lengthSum CrossLocus v) :
    lengthSum v=C53Scalar.psi r ∧ C53OrbitReconstruction.Y v := by
  obtain ⟨π,a,b,c,p,ρ,hπ,hf,hobj,h2,h3,h4,hop⟩ := C53Lemma5.forward v hm
  have hscalar : scalarMax a b c p ρ := by
    refine ⟨hf,?_⟩
    intro A B C P R h
    obtain ⟨w,hw,hlen⟩ := C53Lemma5.converse A B C P R h
    rw [← hlen,← hobj]
    exact hm.2 w hw
  obtain ⟨hbp,hsat⟩ := scalar_saturation a b c p ρ hscalar
  obtain ⟨u,ha,ha1,hau,hu,hsub,heq⟩ := saturated_substitution a b c p ρ hf hbp hsat
  obtain ⟨hupper,hnecessary⟩ := C53Diagonal.comparison_from_scalar r hmax huniq a u ha ha1 hau hu
  have hfamily := hm.2 (C53FeasibleFamily.family r) (C53Lemma5.family_in_cross r hr hr1)
  rw [C53FeasibleFamily.family_length r hr hr1,hobj,hsub] at hfamily
  have hH : C53Diagonal.H a u=C53Scalar.psi r := le_antisymm hupper hfamily
  have hlen : lengthSum v=C53Scalar.psi r := hobj.trans (hsub.trans hH)
  obtain ⟨hbdiag,hDc,hDpair⟩ := heq (hnecessary hH).1
  have hunit4 : ‖v (π 4)‖^2=1 := by
    rw [h4,mul_pow,← hDc]
    exact hsat
  have hunitpair : ‖v (π 3)+v (π 4)‖^2=1 := by
    rw [hop,← hDpair]
    exact hsat
  let σ : Equiv.Perm I := Equiv.swap 3 4
  have hσ0 : σ 0=0 := by decide
  have hσ1 : σ 1=1 := by decide
  have hσ2 : σ 2=2 := by decide
  have hσ3 : σ 3=4 := by decide
  have hσ4 : σ 4=3 := by decide
  let θ := σ.trans π
  let w := C53Nondegenerate.relabel θ v
  have hw : w∈zeroBody := C53Nondegenerate.relabel_feasible θ v hm.1.1
  have hw0 : w 0=v (π 0) := by change v (π (σ 0))=v (π 0); rw [hσ0]
  have hw1 : w 1=v (π 1) := by change v (π (σ 1))=v (π 1); rw [hσ1]
  have hw2 : w 2=v (π 2) := by change v (π (σ 2))=v (π 2); rw [hσ2]
  have hw3 : w 3=v (π 4) := by change v (π (σ 3))=v (π 4); rw [hσ3]
  have hw4 : w 4=v (π 3) := by change v (π (σ 4))=v (π 3); rw [hσ4]
  have hy : C53OrbitReconstruction.fixedY w := by
    refine ⟨hw,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [hw3]; exact hunit4
    · rw [hw0,hw2,hπ 0 2 (by decide) (by decide)] <;> norm_num
    · rw [hw0,hw3,hπ 0 4 (by decide) (by decide)] <;> norm_num
    · rw [hw0,hw4,hπ 0 3 (by decide) (by decide)] <;> norm_num
    · rw [hw1,hw2,hπ 1 2 (by decide) (by decide)] <;> norm_num
    · rw [hw1,hw3,hπ 1 4 (by decide) (by decide)] <;> norm_num
    · rw [hw1,hw4,hπ 1 3 (by decide) (by decide)] <;> norm_num
    · rw [hw3,hw4,add_comm]; exact hunitpair
  exact ⟨hlen,θ,hy⟩

/-- Orthogonal maps and relabelings preserve the entire zero-sum body. -/
theorem orbit_feasible (r : ℝ) (hr : 0≤r) (hr1 : r≤1) (v : V)
    (Q : E3 ≃ₗᵢ[ℝ] E3) (π : Equiv.Perm I)
    (hv : ∀ i, v i=Q (U r (π i))) : v∈zeroBody := by
  let w := C53Nondegenerate.relabel π (U r)
  have hw := C53Nondegenerate.relabel_feasible π (U r) (U_feasible r hr hr1)
  have hvw : ∀ i, v i=Q (w i) := hv
  refine ⟨?_,?_,?_⟩
  · calc
      total v = ∑ i : I, Q (w i) := by
        unfold total
        apply Finset.sum_congr rfl
        intro i _
        exact hvw i
      _ = Q (total w) := by unfold total; rw [map_sum]
      _ = 0 := by rw [show total w=0 from hw.1,map_zero]
  · intro i
    rw [hvw i,Q.norm_map]
    exact hw.2.1 i
  · intro i j hij
    rw [hvw i,hvw j,← map_add,Q.norm_map]
    exact hw.2.2 i j hij

/-- Every maximizer on X has the unique optimal orbit, in both directions.
Attainment on X follows from the already proved Lemma 18 and global
attainment; the scalar bound and the two extra equations were proved above. -/
theorem cross_orbit (r : ℝ) (hr : 0≤r) (hr1 : r≤1)
    (hmax : ∀ s : ℝ, 0≤s → s≤1 → C53Scalar.psi s≤C53Scalar.psi r)
    (huniq : ∀ s : ℝ, 0≤s → s≤1 → C53Scalar.psi s=C53Scalar.psi r → s=r)
    (v : V) :
    C53.maximizes lengthSum CrossLocus v ↔
      ∃ Q : E3 ≃ₗᵢ[ℝ] E3, ∃ π : Equiv.Perm I, ∀ i, v i=Q (U r (π i)) := by
  constructor
  · intro hm
    obtain ⟨hlen,hy⟩ := cross_maximum_data r hr hr1 hmax huniq v hm
    obtain ⟨s,hs,hs1,Q,π,hv⟩ := C53OrbitReconstruction.reconstruct_Y v hy
    have hL := C53FinalBridge.orbit_length s v Q π hv hs hs1
    have hsr := huniq s hs hs1 (hL.symm.trans hlen)
    subst s
    exact ⟨Q,π,hv⟩
  · rintro ⟨Q,π,hv⟩
    obtain ⟨w,hw⟩ := exists_zero_maximum_R3
    have hwX := (C53Lemma18.maximum_iff_cross_maximum w).1 hw
    have hL := (cross_maximum_data r hr hr1 hmax huniq w hwX).1
    have hvL := C53FinalBridge.orbit_length r v Q π hv hr hr1
    have hvmax : C53.maximizes lengthSum zeroBody v := by
      refine ⟨orbit_feasible r hr hr1 v Q π hv,?_⟩
      intro z hz
      calc
        lengthSum z ≤ lengthSum w := hw.2 z hz
        _ = lengthSum v := hL.trans hvL.symm
    exact (C53Lemma18.maximum_iff_cross_maximum v).1 hvmax

/-- Unconditional Theorem 1: attainment, sharp value, membership in Y,
and the complete equality orbit on the six-cross-pair locus. -/
theorem theorem1 : ∃ r : ℝ, 2/5<r ∧ r<1/2 ∧
    (∀ s : ℝ, 0≤s → s≤1 → C53Scalar.psi s≤C53Scalar.psi r) ∧
    (∀ s : ℝ, 0≤s → s≤1 → C53Scalar.psi s=C53Scalar.psi r → s=r) ∧
    U r∈CrossLocus ∧ lengthSum (U r)=C53Scalar.psi r ∧
    (∀ v : V, v∈CrossLocus → lengthSum v≤C53Scalar.psi r) ∧
    (∀ v : V, C53.maximizes lengthSum CrossLocus v → C53OrbitReconstruction.Y v) ∧
    (∀ v : V, C53.maximizes lengthSum CrossLocus v ↔
      ∃ Q : E3 ≃ₗᵢ[ℝ] E3, ∃ π : Equiv.Perm I, ∀ i, v i=Q (U r (π i))) := by
  obtain ⟨r,hl,hu,hmax,huniq⟩ := C53Calculus.unique_scalar_maximum
  have hr : 0≤r := by linarith
  have hr1 : r≤1 := by linarith
  have hU := (cross_orbit r hr hr1 hmax huniq (U r)).2
    ⟨LinearIsometryEquiv.refl ℝ E3,Equiv.refl _,fun i => rfl⟩
  have hUL := U_length r hr hr1
  refine ⟨r,hl,hu,hmax,huniq,hU.1,hUL,?_,?_,cross_orbit r hr hr1 hmax huniq⟩
  · intro v hv
    calc
      lengthSum v ≤ lengthSum (U r) := hU.2 v hv
      _ = C53Scalar.psi r := hUL
  · intro v hv
    exact (cross_maximum_data r hr hr1 hmax huniq v hv).2

/-- Removes the sole remaining hypothesis of the earlier normalization bridge. -/
theorem global_orbit (r : ℝ) (hl : 2/5<r) (hu : r<1/2)
    (hmax : ∀ s : ℝ, 0≤s → s≤1 → C53Scalar.psi s≤C53Scalar.psi r) :
    C53FinalBridge.MaxOrbit r := by
  have hr : 0≤r := by linarith
  have hr1 : r≤1 := by linarith
  obtain ⟨s,hs,hs1,hsmax,hsuniq⟩ := C53Calculus.unique_scalar_maximum
  have hs0 : 0≤s := by linarith
  have hsle : s≤1 := by linarith
  have he : C53Scalar.psi r=C53Scalar.psi s :=
    le_antisymm (hsmax r hr hr1) (hmax s hs0 hsle)
  have hrs := hsuniq r hr hr1 he
  have huniq : ∀ x : ℝ, 0≤x → x≤1 → C53Scalar.psi x=C53Scalar.psi r → x=r := by
    intro x hx hx1 h
    exact (hsuniq x hx hx1 (h.trans he)).trans hrs.symm
  intro v
  exact (C53Lemma18.maximum_iff_cross_maximum v).trans (cross_orbit r hr hr1 hmax huniq v)

/-- Theorem 2, exactly the pre-existing full sharp specification.
No graph exclusion, scalar comparison or equality-orbit hypothesis remains. -/
theorem theorem2 : C53Target.FullSharpSpec :=
  C53FinalBridge.full_spec_of_global_orbit global_orbit

#print C53Target.FullSharpSpec
#print axioms C53Lemma5.forward
#print axioms C53Lemma5.converse
#print axioms C53RadialClosure.scalar_saturation
#print axioms C53Diagonal.comparison_from_scalar
#print axioms C53OrbitReconstruction.reconstruct_Y
#print axioms C53Calculus.unique_scalar_maximum
#print axioms C53Lemma18.global_coverage
#print axioms C53FinalBridge.full_spec_of_global_orbit
#print axioms saturated_substitution
#print axioms cross_maximum_data
#print axioms orbit_feasible
#print axioms cross_orbit
#print axioms theorem1
#print axioms global_orbit
#print axioms theorem2
end C53Final
