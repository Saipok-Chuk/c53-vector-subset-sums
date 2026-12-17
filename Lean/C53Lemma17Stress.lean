import C53TriangleStress
import C53ActualGraphFrames
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Lemma 17, opening paragraph of bull.tex. All data come from a
single actual stress system. The shift and scale are those of the paper.
The endpoint equalities are excluded by the actual Gram row differences. -/
open scoped BigOperators Matrix
noncomputable section
namespace C53Lemma17Stress
open C53Reduction C53Existence C53KKT C53GraphLift C53ExactGraphInputs
open C53ForbiddenGraphs
abbrev Z := ZeroSum E3
set_option maxHeartbeats 8000000

private theorem sum5 {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    (∑ i, f i)=f 0+(f 1+(f 2+(f 3+f 4))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;> rfl

private theorem square_lt_imp_lt {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (h : a^2<b^2) : a<b := by
  by_contra! hn
  have he := mul_nonneg (sub_nonneg.mpr hn) (add_nonneg ha hb)
  nlinarith only [he,h]

/-- The five products for the shifted coordinates of the manuscript. -/
theorem products (y H : Fin 5 → ℝ) (hy0 : y 0=0)
    (hp : ∀ i j, i≠j → 0≤H i+H j-y i*y j)
    (hz : ∀ i j, bull i j=true → H i+H j=y i*y j) :
    0≤y 1*(y 4-y 2) ∧ 0≤y 1*(y 2-y 3) ∧
    0≤y 2*(y 1-y 3) ∧ 0≤y 4*(y 1-y 2) ∧ 0≤y 4*(y 1-y 3) := by
  have he : y=(![0,y 1,y 2,y 3,y 4] : Fin 5→ℝ) := by
    funext i
    fin_cases i <;> simp [hy0]
  exact C53ExactGraphInputs.bull_affine_products (y 1) (y 2) (y 3) (y 4) H
    (by rw [← he]; exact hp) (by rw [← he]; exact hz)

/-- The shifted P coordinate cannot vanish (paper's first case). -/
theorem first_nonzero (y H : Fin 5 → ℝ) (hy0 : y 0=0) (hno : NoTriple y)
    (hp : ∀ i j, i≠j → 0≤H i+H j-y i*y j)
    (hz : ∀ i j, bull i j=true → H i+H j=y i*y j) : y 1≠0 := by
  intro h1
  obtain ⟨_,_,hqu,hvq,hvu⟩ := products y H hy0 hp hz
  have h2 : y 2≠0 := by
    intro h
    exact hno 0 1 2 (by decide) (by decide) (by decide) (by rw [hy0,h1,h]; exact ⟨rfl,rfl⟩)
  have h3 : y 3≠0 := by
    intro h
    exact hno 0 1 3 (by decide) (by decide) (by decide) (by rw [hy0,h1,h]; exact ⟨rfl,rfl⟩)
  have h4 : y 4≠0 := by
    intro h
    exact hno 0 1 4 (by decide) (by decide) (by decide) (by rw [hy0,h1,h]; exact ⟨rfl,rfl⟩)
  rw [h1,zero_sub] at hqu hvq hvu
  rcases lt_or_gt_of_ne h2 with hq|hq
  · have hu : 0<y 3 := by
      by_contra! hn
      have hn' : y 3<0 := lt_of_le_of_ne hn h3
      have hbad := mul_neg_of_neg_of_pos hq (neg_pos.mpr hn')
      linarith only [hbad,hqu]
    have hv : 0<y 4 := by
      by_contra! hn
      have hn' : y 4<0 := lt_of_le_of_ne hn h4
      have hbad := mul_neg_of_neg_of_pos hn' (neg_pos.mpr hq)
      linarith only [hbad,hvq]
    have hbad := mul_neg_of_pos_of_neg hv (neg_lt_zero.mpr hu)
    linarith only [hbad,hvu]
  · have hu : y 3<0 := by
      by_contra! hn
      have hn' : 0<y 3 := lt_of_le_of_ne hn (Ne.symm h3)
      have hbad := mul_neg_of_pos_of_neg hq (neg_lt_zero.mpr hn')
      linarith only [hbad,hqu]
    have hv : y 4<0 := by
      by_contra! hn
      have hn' : 0<y 4 := lt_of_le_of_ne hn (Ne.symm h4)
      have hbad := mul_neg_of_pos_of_neg hn' (neg_lt_zero.mpr hq)
      linarith only [hbad,hvq]
    have hbad := mul_neg_of_neg_of_pos hv (neg_pos.mpr hu)
    linarith only [hbad,hvu]

/-- After scaling P to one, the weak bounds preceding the singleton comparison. -/
theorem normalized_signs (y H : Fin 5 → ℝ) (hy0 : y 0=0) (hy1 : y 1=1)
    (hno : NoTriple y)
    (hp : ∀ i j, i≠j → 0≤H i+H j-y i*y j)
    (hz : ∀ i j, bull i j=true → H i+H j=y i*y j) :
    0≤y 2 ∧ y 3≤y 2 ∧ y 2≤y 4 ∧ y 2≤1 ∧ y 3<1 ∧ 0<y 4 := by
  obtain ⟨h1,h2,h3,h4,_⟩ := products y H hy0 hp hz
  rw [hy1,one_mul] at h1 h2
  rw [hy1] at h3 h4
  have huk : y 3≤y 2 := sub_nonneg.mp h2
  have hkv : y 2≤y 4 := sub_nonneg.mp h1
  have hk : 0≤y 2 := by
    by_contra! hn
    have hbad := mul_neg_of_neg_of_pos hn (show 0<1-y 3 by linarith only [hn,huk])
    linarith only [hbad,h3]
  have hv : 0<y 4 := by
    by_contra! hn
    have hk0 : y 2=0 := by linarith only [hk,hkv,hn]
    have hv0 : y 4=0 := by linarith only [hk,hkv,hn]
    exact hno 0 2 4 (by decide) (by decide) (by decide) (by rw [hy0,hk0,hv0]; exact ⟨rfl,rfl⟩)
  have hk1 : y 2≤1 := by
    by_contra! hn
    have hbad := mul_neg_of_pos_of_neg hv (sub_neg.mpr hn)
    linarith only [hbad,h4]
  have hu1 : y 3<1 := by
    by_contra! hn
    have hk' : y 2=1 := by linarith only [hk1,huk,hn]
    have hu' : y 3=1 := by linarith only [hk1,huk,hn]
    exact hno 1 2 3 (by decide) (by decide) (by decide) (by rw [hy1,hk',hu']; exact ⟨rfl,rfl⟩)
  exact ⟨hk,huk,hkv,hk1,hu1,hv⟩

/-- Equal stress terms imply equal lengths even if one singleton could
be unit. This is the complementary-weight argument of the paper. -/
private theorem equal_length (a b wa wb F : ℝ) (ha : 0<a) (hb : 0<b)
    (ha1 : a≤1) (hb1 : b≤1) (hwa : 0≤wa) (hwb : 0≤wb)
    (hza : a<1 → wa=0) (hzb : b<1 → wb=0)
    (hra : 1/a=wa+F) (hrb : 1/b=wb+F) : a=b := by
  apply le_antisymm
  · by_contra! h
    have hz := hzb (lt_of_lt_of_le h ha1)
    have hi : 1/a<1/b := (div_lt_div_iff₀ ha hb).2 (by simpa using h)
    linarith only [hra,hrb,hwa,hz,hi]
  · by_contra! h
    have hz := hza (lt_of_lt_of_le h hb1)
    have hi : 1/b<1/a := (div_lt_div_iff₀ hb ha).2 (by simpa using h)
    linarith only [hra,hrb,hwb,hz,hi]

/-- Subtraction of actual Gram rows, expressed in the pair-slack
coordinates. This is valid also for the constant kernel vector. -/
theorem delta_row_difference (v : Z) (y : Fin 5→ℝ)
    (hk : (∑ k, y k • v.val k)=0) (i j : Fin 5)
    (hlen : ‖v.val i‖=‖v.val j‖) :
    (∑ k : Fin 5, (C53Slack.delta v.val i k-C53Slack.delta v.val j k)*y k)=0 := by
  have hrow (a : Fin 5) : (∑ k : Fin 5, y k*inner ℝ (v.val a) (v.val k))=0 := by
    have he := congrArg (fun z : E3 => inner ℝ (v.val a) z) hk
    simpa only [inner_sum,real_inner_smul_right,inner_zero_right] using he
  have he (k : Fin 5) : (C53Slack.delta v.val i k-C53Slack.delta v.val j k)*y k=
      -2*(y k*inner ℝ (v.val i) (v.val k)-y k*inner ℝ (v.val j) (v.val k)) := by
    unfold C53Slack.delta
    rw [norm_add_sq_real,norm_add_sq_real,hlen]
    ring
  calc
    _ = ∑ k : Fin 5, -2*(y k*inner ℝ (v.val i) (v.val k)-y k*inner ℝ (v.val j) (v.val k)) :=
      Finset.sum_congr rfl (fun k _ => he k)
    _ = -2*((∑ k : Fin 5, y k*inner ℝ (v.val i) (v.val k))-
             (∑ k : Fin 5, y k*inner ℝ (v.val j) (v.val k))) := by
      rw [← Finset.mul_sum,Finset.sum_sub_distrib]
    _ = 0 := by rw [hrow i,hrow j]; ring

private theorem diagonal_eq (v : Z) (i j : Fin 5) (h : ‖v.val i‖=‖v.val j‖) :
    C53Slack.delta v.val i i=C53Slack.delta v.val j j := by
  simp only [C53Slack.delta,norm_add_sq_real,real_inner_self_eq_norm_sq,h]

/-- The equal-coordinate endpoints contradict the inactive slacks, as
in the two Gram row subtractions in bull.tex. -/
theorem strict_endpoints (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=bull) (k u w : ℝ) (y : Fin 5→ℝ)
    (hy0 : y 0=0) (hy1 : y 1=1) (hy2 : y 2=k) (hy3 : y 3=u) (hy4 : y 4=w)
    (hk : (∑ i, y i • v.val i)=0)
    (huk : u≤k) (hkw : k≤w)
    (hlen23 : u=k → ‖v.val 2‖=‖v.val 3‖)
    (hlen24 : w=k → ‖v.val 2‖=‖v.val 4‖) : u<k ∧ k<w := by
  let d := C53Slack.delta v.val
  have sym (i j : Fin 5) : d i j=d j i := C53Slack.delta_symm v.val i j
  have h01 : 0<d 0 1 := slack_positive v hm.1 0 1 (by rw [hg]; decide)
  have h02 : 0<d 0 2 := slack_positive v hm.1 0 2 (by rw [hg]; decide)
  have h12 : 0<d 1 2 := slack_positive v hm.1 1 2 (by rw [hg]; decide)
  have z04 : d 0 4=0 := slack_zero v 0 4 (by decide) (by rw [hg]; decide)
  have z13 : d 1 3=0 := slack_zero v 1 3 (by decide) (by rw [hg]; decide)
  have z23 : d 2 3=0 := slack_zero v 2 3 (by decide) (by rw [hg]; decide)
  have z24 : d 2 4=0 := slack_zero v 2 4 (by decide) (by rw [hg]; decide)
  have z34 : d 3 4=0 := slack_zero v 3 4 (by decide) (by rw [hg]; decide)
  constructor
  · by_contra! hn
    have he : u=k := le_antisymm huk hn
    have hlen := hlen23 he
    have hdiag : d 2 2=d 3 3 := diagonal_eq v 2 3 hlen
    have hr := delta_row_difference v y hk 2 3 hlen
    change (∑ j : Fin 5, (d 2 j-d 3 j)*y j)=0 at hr
    rw [sum5,hy0,hy1,hy2,hy3,hy4,he, sym 2 1,sym 3 1,sym 3 2,hdiag,z13,z23,z24,z34] at hr
    ring_nf at hr
    linarith only [hr,h12]
  · by_contra! hn
    have he : w=k := le_antisymm hn hkw
    have hlen := hlen24 he
    have hdiag : d 2 2=d 4 4 := diagonal_eq v 2 4 hlen
    have hr := delta_row_difference v y hk 2 4 hlen
    change (∑ j : Fin 5, (d 2 j-d 4 j)*y j)=0 at hr
    rw [sum5,hy0,hy1,hy2,hy3,hy4,he,sym 2 1,sym 4 1,sym 4 2,sym 4 3,hdiag,z23,z24,z34] at hr
    ring_nf at hr
    have hz : (∑ i : Fin 5, (1:ℝ) • v.val i)=0 := by
      have hsum : (∑ i : Fin 5, v.val i)=0 := v.property
      simpa only [one_smul] using hsum
    have hs := delta_row_difference v (fun _ => (1:ℝ)) hz 2 4 hlen
    change (∑ j : Fin 5, (d 2 j-d 4 j)*1)=0 at hs
    rw [sum5,sym 2 0,sym 4 0,sym 2 1,sym 4 1,sym 4 2,sym 4 3,hdiag,z04,z23,z24,z34] at hs
    linarith only [hr,hs,h02]

/-- Data needed for the circle and the subsequent normalized equations.
The five singleton terms are expressed with the very same affine kernel. -/
structure BullData (v : Z) where
  y : Fin 5→ℝ
  H : Fin 5→ℝ
  σ : Fin 5→ℝ
  θ : ℝ
  theta_pos : 0<θ
  zero0 : y 0=0
  one1 : y 1=1
  pos3 : 0<y 3
  order32 : y 3<y 2
  order24 : y 2<y 4
  lt4 : y 4<1
  kernel : (∑ i, y i • v.val i)=0
  noTriple : NoTriple y
  sigma_nonneg : ∀ i, 0≤σ i
  sigma_strict : ∀ i, ‖v.val i‖<1 → σ i=0
  pair_nonneg : ∀ i j, i≠j → 0≤H i+H j-y i*y j
  inactive_eq : ∀ i j, bull i j=true → H i+H j=y i*y j
  reciprocal : ∀ i, 1/‖v.val i‖=σ i+θ*C53TriangleStress.f y H i
  strict0 : ‖v.val 0‖<1
  strict1 : ‖v.val 1‖<1
  sigma0 : σ 0=0
  sigma1 : σ 1=0
  terms0 : C53TriangleStress.f y H 0=y 4
  terms1 : C53TriangleStress.f y H 1=1-y 3
  terms2 : C53TriangleStress.f y H 2=y 4+(y 2)^2-y 2*(y 3+y 4)
  terms3 : C53TriangleStress.f y H 3=y 2+y 4+(y 3)^2-y 3*(1+y 2+y 4)
  terms4 : C53TriangleStress.f y H 4=y 4*(1+y 4-y 2-y 3)

theorem actual_data (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=bull) : Nonempty (BullData v) := by
  obtain ⟨l,η,σ,τ,hτ,hno,hl,hkl,hσ,hstrict,hpair,hzero,hrec⟩ :=
    C53SingletonStress.actual_singleton_stress v hm
  let e : Fin 5→ℝ := fun i => η i/τ
  have hepair (i j : Fin 5) : e i+e j-l i*l j=(η i+η j-τ*l i*l j)/τ := by
    dsimp only [e]
    field_simp [hτ.ne'] <;> ring
  have hp0 (i j : Fin 5) (hij : i≠j) : 0≤e i+e j-l i*l j := by
    rw [hepair]
    exact div_nonneg (hpair i j hij) hτ.le
  have hz0 (i j : Fin 5) (hij : bull i j=true) : e i+e j=l i*l j := by
    have h := hzero i j (by rw [hg]; exact hij)
    dsimp only [e]
    field_simp [hτ.ne'] <;> nlinarith only [h]
  let y₀ : Fin 5→ℝ := fun i => (1:ℝ)*(l i-l 0)
  let H₀ : Fin 5→ℝ := fun i => (1:ℝ)^2*(e i-l 0*l i+(l 0)^2/2)
  have hshift : NoTriple y₀ ∧ (∀ i j, i≠j → 0≤H₀ i+H₀ j-y₀ i*y₀ j) ∧
      (∀ i j, bull i j=true → H₀ i+H₀ j=y₀ i*y₀ j) :=
    affine_pair_stress l e 1 (l 0) bull hno one_ne_zero hp0 hz0
  have hP := first_nonzero y₀ H₀ (by simp [y₀]) hshift.1 hshift.2.1 hshift.2.2
  have hr : l 1-l 0≠0 := by simpa only [y₀,one_mul] using hP
  let a : ℝ := 1/(l 1-l 0)
  let b : ℝ := -a*l 0
  let y : Fin 5→ℝ := fun i => a*(l i-l 0)
  let H : Fin 5→ℝ := fun i => a^2*(e i-l 0*l i+(l 0)^2/2)
  let θ : ℝ := τ/a^2
  have ha : a≠0 := div_ne_zero one_ne_zero hr
  have hθ : 0<θ := div_pos hτ (sq_pos_of_ne_zero ha)
  have hc : θ*a^2=τ := by
    dsimp only [θ]
    exact div_mul_cancel₀ τ (pow_ne_zero 2 ha)
  have hy0 : y 0=0 := by simp [y]
  have hy1 : y 1=1 := by
    dsimp only [y,a]
    field_simp [hr]
  obtain ⟨hyn,hyp,hyz⟩ := affine_pair_stress l e a (l 0) bull hno ha hp0 hz0
  obtain ⟨hk,huk,hkv,hk1,hu1,hv⟩ := normalized_signs y H hy0 hy1 hyn hyp hyz
  have hyfun : y=(fun j => a*l j+b) := by funext j; dsimp [y,b]; ring
  have hHfun : H=(fun j => a^2*e j+a*b*l j+b^2/2) := by funext j; dsimp [H,b]; ring
  have hf (i : Fin 5) : C53TriangleStress.f y H i=a^2*(e i+(∑ j,e j)+2*(l i)^2) := by
    rw [hyfun,hHfun]
    exact C53SingletonStress.affine_singleton l e a b hl i
  have hesum : (∑ j,e j)=(∑ j,η j)/τ := by simp only [e,Finset.sum_div]
  have hfrep (i : Fin 5) : θ*C53TriangleStress.f y H i=η i+(∑ j,η j)+2*τ*(l i)^2 := by
    calc
      _ = θ*(a^2*(e i+(∑ j,e j)+2*(l i)^2)) := by rw [hf i]
      _ = τ*(e i+(∑ j,e j)+2*(l i)^2) := by rw [← mul_assoc,hc]
      _ = _ := by
        rw [hesum]
        dsimp only [e]
        field_simp [hτ.ne'] <;> ring
  have hrec' (i : Fin 5) : 1/‖v.val i‖=σ i+θ*C53TriangleStress.f y H i := by
    rw [hfrep]
    linarith only [hrec i]
  have hInactive : ∀ i j : Fin 5, bull i j=true → H i+H j=y i*y j := hyz
  have g01 : H 0+H 1=0 := by
    calc
      _ = y 0*y 1 := hInactive 0 1 (by decide)
      _ = 0 := by simp only [hy0,zero_mul]
  have g02 : H 0+H 2=0 := by
    calc
      _ = y 0*y 2 := hInactive 0 2 (by decide)
      _ = 0 := by simp only [hy0,zero_mul]
  have g12 : H 1+H 2=y 2 := by
    calc
      _ = y 1*y 2 := hInactive 1 2 (by decide)
      _ = y 2 := by simp only [hy1,one_mul]
  have g03 : H 0+H 3=0 := by
    calc
      _ = y 0*y 3 := hInactive 0 3 (by decide)
      _ = 0 := by simp only [hy0,zero_mul]
  have g14 : H 1+H 4=y 4 := by
    calc
      _ = y 1*y 4 := hInactive 1 4 (by decide)
      _ = y 4 := by simp only [hy1,one_mul]
  have hyvec : y=(![0,1,y 2,y 3,y 4] : Fin 5→ℝ) := by
    funext i
    fin_cases i <;> simp [hy0,hy1]
  have terms := C53TriangleStress.bull_terms (y 2) (y 3) (y 4) H g01 g02 g12 g03 g14
  dsimp only at terms
  rw [← hyvec] at terms
  obtain ⟨f0,f1,f2,f3,f4⟩ := terms
  have diffs := C53TriangleStress.bull_differences (y 2) (y 3) (y 4) H g01 g02 g12 g03 g14
  dsimp only at diffs
  rw [← hyvec] at diffs
  obtain ⟨df03,df14,df32,df42⟩ := diffs
  have hpos := C53FeasibleFamily.positive_at_maximum v.val hm
  have hbound := hm.1.2.1
  obtain ⟨hs03,hs14⟩ := bull_slack v hm hg
  have hd01 := slack_positive v hm.1 0 1 (by rw [hg]; decide)
  have hd02 := slack_positive v hm.1 0 2 (by rw [hg]; decide)
  have hd12 := slack_positive v hm.1 1 2 (by rw [hg]; decide)
  unfold C53Slack.x at hs03 hs14
  have len03 : ‖v.val 0‖<‖v.val 3‖ :=
    square_lt_imp_lt (hpos 0).le (hpos 3).le (by linarith only [hs03,hd01,hd02])
  have len14 : ‖v.val 1‖<‖v.val 4‖ :=
    square_lt_imp_lt (hpos 1).le (hpos 4).le (by linarith only [hs14,hd01,hd12])
  have strict0 := lt_of_lt_of_le len03 (hbound 3)
  have strict1 := lt_of_lt_of_le len14 (hbound 4)
  have z0 := hstrict 0 strict0
  have z1 := hstrict 1 strict1
  have cmp03 : 1/‖v.val 3‖<1/‖v.val 0‖ :=
    (div_lt_div_iff₀ (hpos 3) (hpos 0)).2 (by simpa using len03)
  have cmp14 : 1/‖v.val 4‖<1/‖v.val 1‖ :=
    (div_lt_div_iff₀ (hpos 4) (hpos 1)).2 (by simpa using len14)
  have f03 : 0<(y 3-y 2)*(1-y 3)+y 3*y 4 := by
    have hmul : 0<θ*(C53TriangleStress.f y H 0-C53TriangleStress.f y H 3) := by
      nlinarith only [hrec' 0,hrec' 3,z0,hσ 3,cmp03]
    rw [df03] at hmul
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hθ.le hn)) hmul
  have f14 : 0<(1-y 4)*(1-y 3)-y 4*(y 4-y 2) := by
    have hmul : 0<θ*(C53TriangleStress.f y H 1-C53TriangleStress.f y H 4) := by
      nlinarith only [hrec' 1,hrec' 4,z1,hσ 4,cmp14]
    rw [df14] at hmul
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hθ.le hn)) hmul
  obtain ⟨hu,hv1⟩ := C53TriangleStress.bull_inner_signs (y 2) (y 3) (y 4) hk huk hkv hk1 hu1 hv f03 f14
  have hker : (∑ i, y i • v.val i)=0 := by
    have hvec := C53StressInputs.coord_kernel v.val l hkl
    rw [hyfun]
    simp only [add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,
      hvec,show (∑ i, v.val i)=0 from v.property,smul_zero,add_zero]
  have hlen23 (he : y 3=y 2) : ‖v.val 2‖=‖v.val 3‖ := by
    have he' : C53TriangleStress.f y H 3=C53TriangleStress.f y H 2 := by
      rw [he,sub_self,zero_mul] at df32
      exact sub_eq_zero.mp df32
    apply equal_length _ _ (σ 2) (σ 3) (θ*C53TriangleStress.f y H 2)
      (hpos 2) (hpos 3) (hbound 2) (hbound 3) (hσ 2) (hσ 3) (hstrict 2) (hstrict 3) (hrec' 2)
    simpa only [he'] using hrec' 3
  have hlen24 (he : y 4=y 2) : ‖v.val 2‖=‖v.val 4‖ := by
    have he' : C53TriangleStress.f y H 4=C53TriangleStress.f y H 2 := by
      rw [he,sub_self,zero_mul] at df42
      exact sub_eq_zero.mp df42
    apply equal_length _ _ (σ 2) (σ 4) (θ*C53TriangleStress.f y H 2)
      (hpos 2) (hpos 4) (hbound 2) (hbound 4) (hσ 2) (hσ 4) (hstrict 2) (hstrict 4) (hrec' 2)
    simpa only [he'] using hrec' 4
  obtain ⟨hu2,hv2⟩ := strict_endpoints v hm hg (y 2) (y 3) (y 4) y hy0 hy1 rfl rfl rfl hker huk hkv hlen23 hlen24
  exact ⟨{
    y := y
    H := H
    σ := σ
    θ := θ
    theta_pos := hθ
    zero0 := hy0
    one1 := hy1
    pos3 := hu
    order32 := hu2
    order24 := hv2
    lt4 := hv1
    kernel := hker
    noTriple := hyn
    sigma_nonneg := hσ
    sigma_strict := hstrict
    pair_nonneg := hyp
    inactive_eq := hyz
    reciprocal := hrec'
    strict0 := strict0
    strict1 := strict1
    sigma0 := z0
    sigma1 := z1
    terms0 := f0
    terms1 := f1
    terms2 := f2
    terms3 := f3
    terms4 := f4 }⟩

#print axioms products
#print axioms first_nonzero
#print axioms normalized_signs
#print axioms delta_row_difference
#print axioms strict_endpoints
#print axioms actual_data
end C53Lemma17Stress
