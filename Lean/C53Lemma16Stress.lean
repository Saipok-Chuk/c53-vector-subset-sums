import C53TriangleStress
import C53ActualGraphFrames
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Lemma 16 of triangle.tex, before the sphere variation. Normalize the
actual stress by shifting the kernel and choosing its larger triangle
coordinate. The swap of 1 and 2 is kept as a two-case scalar identity,
so no relabeling of the actual tuple is necessary. -/
open scoped BigOperators Matrix
noncomputable section
namespace C53Lemma16Stress
open C53Reduction C53Existence C53KKT C53GraphLift C53ExactGraphInputs
open C53GraphGeometry C53GraphArcs C53ActualGraphFrames C53ForbiddenGraphs
abbrev Z := ZeroSum E3
set_option maxHeartbeats 8000000

private theorem sum5 {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    (∑ i, f i)=f 0+(f 1+(f 2+(f 3+f 4))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;> rfl
private theorem dot3 (x y : V3) : dot x y=x 0*y 0+x 1*y 1+x 2*y 2 := by
  simp only [dot,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change x 0*y 0+(x 1*y 1+x 2*y 2)=_
  ring
private theorem sq3 (x : V3) : C53GraphGeometry.sq x=x 0*x 0+x 1*x 1+x 2*x 2 := dot3 x x
private theorem normraw (v : Z) (i : Fin 5) : C53GraphGeometry.sq (raw v i)=‖v.val i‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [C53GraphGeometry.sq,dot,raw,pow_two]
private theorem pairraw (v : Z) (i j : Fin 5) : C53GraphGeometry.sq (raw v i+raw v j)=‖v.val i+v.val j‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [C53GraphGeometry.sq,dot,raw,pow_two]

/-- Choose the larger of the two shifted triangle coordinates, including
both possible orders without altering the labels of the tuple. -/
theorem choose_scale (l : Fin 5 → ℝ) (hno : NoTriple l) :
    ∃ r p : ℝ, r≠0 ∧ p≤1 ∧
      (((l 1-l 0)/r=p ∧ (l 2-l 0)/r=1) ∨
       ((l 1-l 0)/r=1 ∧ (l 2-l 0)/r=p)) := by
  have hne : ¬(l 1-l 0=0 ∧ l 2-l 0=0) := by
    rintro ⟨h1,h2⟩
    exact hno 0 1 2 (by decide) (by decide) (by decide) ⟨by linarith,by linarith⟩
  have ratio_le (a b : ℝ) (hb : b≠0) (h : |a|≤|b|) : a/b≤1 := by
    calc
      a/b ≤ |a/b| := le_abs_self _
      _ = |a|/|b| := abs_div a b
      _ ≤ 1 := (div_le_iff₀ (abs_pos.mpr hb)).2 (by simpa using h)
  by_cases h : |l 1-l 0|≤|l 2-l 0|
  · have hr : l 2-l 0≠0 := by
      intro he
      rw [he,abs_zero] at h
      have h1 : l 1-l 0=0 := by
        by_contra hn
        exact (not_lt_of_ge h) (abs_pos.mpr hn)
      exact hne ⟨h1,he⟩
    exact ⟨l 2-l 0,(l 1-l 0)/(l 2-l 0),hr,ratio_le _ _ hr h,Or.inl ⟨rfl,div_self hr⟩⟩
  · have hr : l 1-l 0≠0 := by
      intro he
      rw [he,abs_zero] at h
      exact h (abs_nonneg _)
    exact ⟨l 1-l 0,(l 2-l 0)/(l 1-l 0),hr,ratio_le _ _ hr (le_of_lt (lt_of_not_ge h)),Or.inr ⟨div_self hr,rfl⟩⟩

/-- The four nonnegative complementary pair multipliers give the signs
in the paper. The second branch is precisely the interchange of 1,2. -/
theorem normalized_signs (y H : Fin 5 → ℝ) (p : ℝ)
    (hp : p≤1) (hy0 : y 0=0)
    (hor : (y 1=p ∧ y 2=1) ∨ (y 1=1 ∧ y 2=p))
    (hno : NoTriple y)
    (hpair : ∀ i j, i≠j → 0≤H i+H j-y i*y j)
    (hz : ∀ i j, tail i j=true → H i+H j=y i*y j) :
    0≤p ∧ y 3<0 ∧ y 4<0 := by
  have g01 := hz 0 1 (by decide)
  have g02 := hz 0 2 (by decide)
  have g12 := hz 1 2 (by decide)
  have g03 := hz 0 3 (by decide)
  have g34 := hz 3 4 (by decide)
  have n13 := hpair 1 3 (by decide)
  have n23 := hpair 2 3 (by decide)
  have n14 := hpair 1 4 (by decide)
  have n24 := hpair 2 4 (by decide)
  have n04 := hpair 0 4 (by decide)
  rw [hy0,zero_mul] at g01 g02 g03 n04
  rcases hor with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [h1,h2] at g12
    rw [h1] at n13 n14
    rw [h2] at n23 n24
    apply tail_kernel_signs p (y 3) (y 4) hp
    · nlinarith only [g01,g02,g12,n13,g03]
    · nlinarith only [g01,g02,g12,n23,g03]
    · nlinarith only [g01,g02,g12,n24,g03,g34]
    · nlinarith only [g01,g02,g12,n04,g03,g34]
    · rintro ⟨ha,hb⟩
      exact hno 1 2 3 (by decide) (by decide) (by decide) (by rw [h1,h2,ha,hb]; exact ⟨rfl,rfl⟩)
    · rintro ⟨ha,hb⟩
      exact hno 0 1 3 (by decide) (by decide) (by decide) (by rw [hy0,h1,ha,hb]; exact ⟨rfl,rfl⟩)
    · rintro ⟨ha,hb⟩
      exact hno 0 1 4 (by decide) (by decide) (by decide) (by rw [hy0,h1,ha,hb]; exact ⟨rfl,rfl⟩)
  · rw [h1,h2] at g12
    rw [h1] at n13 n14
    rw [h2] at n23 n24
    apply tail_kernel_signs p (y 3) (y 4) hp
    · nlinarith only [g01,g02,g12,n23,g03]
    · nlinarith only [g01,g02,g12,n13,g03]
    · nlinarith only [g01,g02,g12,n14,g03,g34]
    · nlinarith only [g01,g02,g12,n04,g03,g34]
    · rintro ⟨ha,hb⟩
      exact hno 1 2 3 (by decide) (by decide) (by decide) (by rw [h1,h2,ha,hb]; exact ⟨rfl,rfl⟩)
    · rintro ⟨ha,hb⟩
      exact hno 0 2 3 (by decide) (by decide) (by decide) (by rw [hy0,h2,ha,hb]; exact ⟨rfl,rfl⟩)
    · rintro ⟨ha,hb⟩
      exact hno 0 2 4 (by decide) (by decide) (by decide) (by rw [hy0,h2,ha,hb]; exact ⟨rfl,rfl⟩)

/-- Sum the four f_i and compute the weight of 04 as in the manuscript.
The sum is invariant under the optional swap of 1,2. -/
theorem normalized_terms (y H : Fin 5 → ℝ) (p s t : ℝ)
    (hy0 : y 0=0) (hor : (y 1=p ∧ y 2=1) ∨ (y 1=1 ∧ y 2=p))
    (hy3 : y 3= -s) (hy4 : y 4= -t)
    (hz : ∀ i j, tail i j=true → H i+H j=y i*y j) :
    C53TriangleStress.f y H 1+C53TriangleStress.f y H 2+
      C53TriangleStress.f y H 3+C53TriangleStress.f y H 4=(1+p+s+t)^2+s*t-p ∧
    H 0+H 4-y 0*y 4=s*t-p := by
  have g01 := hz 0 1 (by decide)
  have g02 := hz 0 2 (by decide)
  have g12 := hz 1 2 (by decide)
  have g03 := hz 0 3 (by decide)
  have g34 := hz 3 4 (by decide)
  have hprod : y 1*y 2=p := by rcases hor with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> ring
  rw [hy0,zero_mul] at g01 g02 g03
  rw [hprod] at g12
  rw [hy3,hy4] at g34
  have hH0 : H 0= -p/2 := by linarith only [g01,g02,g12]
  have hH1 : H 1=p/2 := by linarith only [g01,hH0]
  have hH2 : H 2=p/2 := by linarith only [g02,hH0]
  have hH3 : H 3=p/2 := by linarith only [g03,hH0]
  have hH4 : H 4=s*t-p/2 := by nlinarith only [g34,hH3]
  constructor
  · rcases hor with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      simp only [C53TriangleStress.f,sum5,hy0,h1,h2,hy3,hy4,hH0,hH1,hH2,hH3,hH4] <;> ring
  · rw [hy0,hy4,hH0,hH4]; ring

/-- A normalized kernel relation gives the strict interval for W·B.
Only the sum of the first two normalized coordinates enters this projection. -/
theorem frame_projection (v : Z) (y : Fin 5 → ℝ) (p s t : ℝ)
    (W D E B : V3) (href : raw v=triangleTuple W D E B)
    (hWD : dot W D=0) (hWE : dot W E=0)
    (hy0 : y 0=0) (hor : (y 1=p ∧ y 2=1) ∨ (y 1=1 ∧ y 2=p))
    (hy3 : y 3= -s) (hy4 : y 4= -t)
    (hk : ∀ k : Fin 3, (∑ i : Fin 5,y i*raw v i k)=0) :
    (1+p+s+t)*dot W B=(1+p)*C53GraphGeometry.sq W := by
  have hh (k : Fin 3) : (1+p+s+t)*B k=(1+p)*W k+(y 1-y 2)*D k+(-s+t)*E k := by
    have h := hk k
    rw [href,sum5] at h
    change y 0 * (-(2:ℝ)*W k) + (y 1*(W k-B k+D k) +
      (y 2*(W k-B k-D k) + (y 3*(B k+E k)+y 4*(B k-E k))))=0 at h
    -- Use the concrete vector entries, not a second kernel vector.
    rcases hor with ⟨h1,h2⟩|⟨h1,h2⟩
    · simp [triangleTuple,hy0,h1,h2,hy3,hy4,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at h
      rw [h1,h2]
      linear_combination -h
    · simp [triangleTuple,hy0,h1,h2,hy3,hy4,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at h
      rw [h1,h2]
      linear_combination -h
  simp only [dot3,sq3] at hWD hWE ⊢
  linear_combination W 0*hh 0+W 1*hh 1+W 2*hh 2+(y 1-y 2)*hWD+(-s+t)*hWE

/-- All four moving singleton bounds are strict, by the three pair
identities and the exact slack relation in the paper. -/
theorem moving_strict (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=tail) (W D E B : V3)
    (href : raw v=triangleTuple W D E B)
    (hWD : dot W D=0) (hWE : dot W E=0)
    (hB : 0<dot W B) (hBW : dot W B<C53GraphGeometry.sq W) :
    ‖v.val 1‖<1 ∧ ‖v.val 2‖<1 ∧ ‖v.val 3‖<1 ∧ ‖v.val 4‖<1 := by
  have h01 := slack_positive v hm.1 0 1 (by rw [hg]; decide)
  have h02 := slack_positive v hm.1 0 2 (by rw [hg]; decide)
  have h03 := slack_positive v hm.1 0 3 (by rw [hg]; decide)
  have h04 := slack_zero v 0 4 (by decide) (by rw [hg]; decide)
  have hp1 : ‖v.val 0+v.val 1‖^2=‖v.val 1‖^2+4*dot W B := by
    rw [← pairraw,← normraw,href]
    change C53GraphGeometry.sq (-(2:ℝ) • W+(W-B+D))=C53GraphGeometry.sq (W-B+D)+4*dot W B
    simp only [sq3,dot3,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul] at hWD ⊢
    nlinarith only [hWD]
  have hp2 : ‖v.val 0+v.val 2‖^2=‖v.val 2‖^2+4*dot W B := by
    rw [← pairraw,← normraw,href]
    change C53GraphGeometry.sq (-(2:ℝ) • W+(W-B-D))=C53GraphGeometry.sq (W-B-D)+4*dot W B
    simp only [sq3,dot3,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul] at hWD ⊢
    nlinarith only [hWD]
  have hp4 : ‖v.val 0+v.val 4‖^2=‖v.val 4‖^2+4*C53GraphGeometry.sq W-4*dot W B := by
    rw [← pairraw,← normraw,href]
    change C53GraphGeometry.sq (-(2:ℝ) • W+(B-E))=C53GraphGeometry.sq (B-E)+4*C53GraphGeometry.sq W-4*dot W B
    simp only [sq3,dot3,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul] at hWE ⊢
    nlinarith only [hWE]
  have hs := tail_slack v hm hg
  unfold C53Slack.delta at h01 h02 h03 h04
  unfold C53Slack.x C53Slack.delta at hs
  have strict (a : ℝ) (ha : 0≤a) (h : a^2<1) : a<1 := by
    by_contra! hn
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr hn) (show 0≤a+1 by linarith)]
  have h4 : ‖v.val 4‖^2<1 := by linarith only [hp4,h04,hBW]
  exact ⟨strict _ (norm_nonneg _) (by linarith only [hp1,h01,hB]),
    strict _ (norm_nonneg _) (by linarith only [hp2,h02,hB]),
    strict _ (norm_nonneg _) (by linarith only [h4,hs,h03]),
    strict _ (norm_nonneg _) h4⟩

/-- All inputs to the final spherical variation, from one actual stress
system. The trace field is the paper's trace with the four nonnegative
squared-projection terms omitted. -/
structure TailData (v : Z) where
  W : V3
  D : V3
  E : V3
  B : V3
  l : Fin 5 → ℝ
  η : Fin 5 → ℝ
  σ : Fin 5 → ℝ
  τ : ℝ
  repr : raw v=triangleTuple W D E B
  orthWD : dot W D=0
  orthWE : dot W E=0
  orthDE : dot D E=0
  frame : C53GraphGeometry.sq W+C53GraphGeometry.sq D+C53GraphGeometry.sq E=1
  strict1 : ‖v.val 1‖<1
  strict2 : ‖v.val 2‖<1
  strict3 : ‖v.val 3‖<1
  strict4 : ‖v.val 4‖<1
  tau_pos : 0<τ
  centered : ∑ i,l i=0
  kernel : C53StressInputs.coordMatrix v.val *ᵥ l=0
  pair_nonneg : ∀ i j, i≠j → 0≤η i+η j-τ*l i*l j
  inactive_eq : ∀ i j, actualGraph v i j=true → η i+η j=τ*l i*l j
  reciprocal : ∀ i, 1/‖v.val i‖=σ i+η i+(∑ j,η j)+2*τ*(l i)^2
  sigma1 : σ 1=0
  sigma2 : σ 2=0
  sigma3 : σ 3=0
  sigma4 : σ 4=0
  trace_pos : 0<1/‖v.val 1‖+1/‖v.val 2‖+1/‖v.val 3‖+1/‖v.val 4‖-
    2*(η 0+η 4-τ*l 0*l 4)

theorem actual_data (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=tail) : Nonempty (TailData v) := by
  obtain ⟨l,η,σ,τ,hτ,hno,hl,hkl,hσ,hstrict,hpair,hzero,hrec⟩ :=
    C53SingletonStress.actual_singleton_stress v hm
  obtain ⟨r,p,hr,hp,hor⟩ := choose_scale l hno
  let a : ℝ := 1/r
  let b : ℝ := -a*l 0
  let e : Fin 5 → ℝ := fun i => η i/τ
  let y : Fin 5 → ℝ := fun i => a*(l i-l 0)
  let H : Fin 5 → ℝ := fun i => a^2*(e i-l 0*l i+(l 0)^2/2)
  let θ : ℝ := τ/a^2
  have ha : a≠0 := div_ne_zero one_ne_zero hr
  have hθ : 0<θ := div_pos hτ (sq_pos_of_ne_zero ha)
  have hc : θ*a^2=τ := by
    dsimp only [θ]
    exact div_mul_cancel₀ τ (pow_ne_zero 2 ha)
  have hydiv (i : Fin 5) : y i=(l i-l 0)/r := by dsimp [y,a]; ring
  have hy0 : y 0=0 := by simp [y]
  have hor' : (y 1=p ∧ y 2=1) ∨ (y 1=1 ∧ y 2=p) := by
    rw [hydiv 1,hydiv 2]
    exact hor
  have hepair (i j : Fin 5) : e i+e j-l i*l j=(η i+η j-τ*l i*l j)/τ := by
    dsimp only [e]
    field_simp [hτ.ne'] <;> ring
  have hp0 (i j : Fin 5) (hij : i≠j) : 0≤e i+e j-l i*l j := by
    rw [hepair]
    exact div_nonneg (hpair i j hij) hτ.le
  have hz0 (i j : Fin 5) (hij : tail i j=true) : e i+e j=l i*l j := by
    have h := hzero i j (by rw [hg]; exact hij)
    dsimp only [e]
    field_simp [hτ.ne'] <;> nlinarith only [h]
  obtain ⟨hyn,hyp,hyz⟩ := affine_pair_stress l e a (l 0) tail hno ha hp0 hz0
  obtain ⟨hpp,hu,hv⟩ := normalized_signs y H p hp hy0 hor' hyn hyp hyz
  let s : ℝ := -y 3
  let t : ℝ := -y 4
  have hs : 0<s := neg_pos.mpr hu
  have ht : 0<t := neg_pos.mpr hv
  have hy3 : y 3= -s := by simp [s]
  have hy4 : y 4= -t := by simp [t]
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
  have hwrep (i j : Fin 5) : θ*(H i+H j-y i*y j)=η i+η j-τ*l i*l j := by
    have hh : H i+H j-y i*y j=a^2*(e i+e j-l i*l j) := by dsimp only [H,y]; ring
    calc
      _ = θ*(a^2*(e i+e j-l i*l j)) := by rw [hh]
      _ = τ*(e i+e j-l i*l j) := by rw [← mul_assoc,hc]
      _ = _ := by
        rw [hepair i j]
        field_simp [hτ.ne'] <;> ring
  obtain ⟨W,D,E,B,href,hWD,hWE,hDE,hframe⟩ := triangle_frame v (Or.inr hg)
  have hk (k : Fin 3) : (∑ i : Fin 5,y i*raw v i k)=0 := by
    have hz := C53StressInputs.coord_zero_sum v k
    have hker := congrFun hkl k
    change (∑ i : Fin 5,raw v i k)=0 at hz
    change (∑ i : Fin 5,raw v i k*l i)=0 at hker
    calc
      _ = a*(∑ i : Fin 5,raw v i k*l i)-a*l 0*(∑ i : Fin 5,raw v i k) := by
        simp only [sum5,y]; ring
      _ = 0 := by rw [hz,hker]; ring
  have hproj := frame_projection v y p s t W D E B href hWD hWE hy0 hor' hy3 hy4 hk
  have hW : 0<C53GraphGeometry.sq W := by
    have h := normraw v 0
    rw [href] at h
    change C53GraphGeometry.sq (-(2:ℝ) • W)=‖v.val 0‖^2 at h
    simp only [sq3,Pi.smul_apply,Pi.neg_apply,smul_eq_mul] at h ⊢
    nlinarith only [h,sq_pos_of_pos (C53FeasibleFamily.positive_at_maximum v.val hm 0)]
  have hK : 0<1+p+s+t := by linarith only [hpp,hs,ht]
  have hB : 0<dot W B := by
    by_contra! hn
    have hneg := mul_nonpos_of_nonneg_of_nonpos hK.le hn
    have hpos := mul_pos (show 0<1+p by linarith only [hpp]) hW
    nlinarith only [hproj,hneg,hpos]
  have hBW : dot W B<C53GraphGeometry.sq W := by
    by_contra! hn
    have hnon := mul_nonneg hK.le (sub_nonneg.mpr hn)
    have hpos := mul_pos (add_pos hs ht) hW
    nlinarith only [hproj,hnon,hpos]
  obtain ⟨h1,h2,h3,h4⟩ := moving_strict v hm hg W D E B href hWD hWE hB hBW
  have z1 := hstrict 1 h1
  have z2 := hstrict 2 h2
  have z3 := hstrict 3 h3
  have z4 := hstrict 4 h4
  obtain ⟨hterms,h04⟩ := normalized_terms y H p s t hy0 hor' hy3 hy4 hyz
  have ht1 := hrec 1
  have ht2 := hrec 2
  have ht3 := hrec 3
  have ht4 := hrec 4
  rw [z1,zero_add,← hfrep 1] at ht1
  rw [z2,zero_add,← hfrep 2] at ht2
  rw [z3,zero_add,← hfrep 3] at ht3
  rw [z4,zero_add,← hfrep 4] at ht4
  -- The normalized pair multiplier and the sum of the moving reciprocals.
  have hweight := hwrep 0 4
  rw [h04] at hweight
  have htrace := C53GraphGeometry.tail_trace p s t θ hpp hs ht hθ
  have hsum : 1/‖v.val 1‖+1/‖v.val 2‖+1/‖v.val 3‖+1/‖v.val 4‖=
      θ*((1+p+s+t)^2+s*t-p) := by
    rw [ht1,ht2,ht3,ht4,← hterms]
    ring
  have htrace' : 0<1/‖v.val 1‖+1/‖v.val 2‖+1/‖v.val 3‖+1/‖v.val 4‖-
      2*(η 0+η 4-τ*l 0*l 4) := by
    rw [hsum,← hweight]
    have heq : θ*((1+p+s+t)^2+s*t-p)-2*θ*(s*t-p)=
        θ*((p+s)*(p+t)+(1+s)*(1+t)+(1+s)*(p+s)+t*(1+p+s+t))-2*θ*(s*t-p) := by ring
    -- normalize the association of the multiplier product
    nlinarith only [htrace,heq]
  exact ⟨{
    W := W
    D := D
    E := E
    B := B
    l := l
    η := η
    σ := σ
    τ := τ
    repr := href
    orthWD := hWD
    orthWE := hWE
    orthDE := hDE
    frame := hframe
    strict1 := h1
    strict2 := h2
    strict3 := h3
    strict4 := h4
    tau_pos := hτ
    centered := hl
    kernel := hkl
    pair_nonneg := hpair
    inactive_eq := hzero
    reciprocal := hrec
    sigma1 := z1
    sigma2 := z2
    sigma3 := z3
    sigma4 := z4
    trace_pos := htrace' }⟩

#print axioms choose_scale
#print axioms normalized_signs
#print axioms normalized_terms
#print axioms frame_projection
#print axioms moving_strict
#print axioms actual_data
end C53Lemma16Stress
