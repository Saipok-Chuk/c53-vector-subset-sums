import C53Lemma15Scalar
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! Lemma 15 (triangle.tex), last paragraph: keep W,B and axes fixed,
increase d² by s and decrease e² by s. Use exact rationalized first
increments instead of a derivative API. No feasibility or derivative
hypothesis is assumed in the final exclusion. -/
open scoped BigOperators Topology
open Filter Set
noncomputable section
namespace C53Lemma15End
open C53Reduction C53Existence C53KKT C53GraphLift C53ExactGraphInputs
open C53GraphGeometry C53GraphArcs C53ActualGraphFrames
abbrev Z := ZeroSum E3
set_option maxHeartbeats 16000000

private theorem sum5 {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    (∑ i, f i) = f 0+(f 1+(f 2+(f 3+f 4))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;> rfl

private theorem dot3 (x y : V3) : dot x y=x 0*y 0+x 1*y 1+x 2*y 2 := by
  simp only [dot,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change x 0*y 0+(x 1*y 1+x 2*y 2)=_
  ring
private theorem sq3 (x : V3) : C53GraphGeometry.sq x=x 0*x 0+x 1*x 1+x 2*x 2 := dot3 x x
private theorem sq_nonneg_raw (x : V3) : 0≤C53GraphGeometry.sq x := by
  rw [sq3]
  nlinarith only [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
private theorem dot_symm (x y : V3) : dot x y=dot y x := by
  simp only [dot3]
  ring
private theorem normraw (v : Z) (i : Fin 5) : C53GraphGeometry.sq (raw v i)=‖v.val i‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [C53GraphGeometry.sq,dot,raw,pow_two]
private theorem pairraw (v : Z) (i j : Fin 5) : C53GraphGeometry.sq (raw v i+raw v j)=‖v.val i+v.val j‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [C53GraphGeometry.sq,dot,raw,pow_two]
private theorem norm_sq_raw (x : V3) : ‖(WithLp.toLp 2 x : E3)‖^2=C53GraphGeometry.sq x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [C53GraphGeometry.sq,dot,pow_two]
private theorem norm_bound (x : E3) (hx : ‖x‖^2≤1) : ‖x‖≤1 := by
  by_contra! hn
  nlinarith only [hx,mul_pos (sub_pos.mpr hn) (show 0<‖x‖+1 by positivity)]
private theorem sq_bound (x : E3) (hx : ‖x‖≤1) : ‖x‖^2≤1 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0≤1+‖x‖ by positivity)]
private theorem sq_strict (x : E3) (hx : ‖x‖<1) : ‖x‖^2<1 := by
  nlinarith only [mul_pos (sub_pos.mpr hx) (show 0<1+‖x‖ by positivity)]

private theorem continuous_sq (f : ℝ → V3) (hf : Continuous f) :
    Continuous (fun s => C53GraphGeometry.sq (f s)) := by
  simp only [sq3]
  fun_prop


private theorem dot_scale (x y : V3) (a : ℝ) : dot x (a • y)=a*dot x y := by
  simp only [dot3,Pi.smul_apply,smul_eq_mul]; ring
private theorem dot_scale_left (x y : V3) (a : ℝ) : dot (a • x) y=a*dot x y := by
  rw [dot_symm (a • x) y,dot_scale,dot_symm y x]
private theorem sq_scale (x : V3) (a : ℝ) : C53GraphGeometry.sq (a • x)=a^2*C53GraphGeometry.sq x := by
  simp only [sq3,Pi.smul_apply,smul_eq_mul]; ring

/-- Squared length change on a fixed axis, with signed projection a. -/
theorem radial_change (X U : V3) (r R a : ℝ) (hr : 0<r)
    (hu : C53GraphGeometry.sq U=r^2) (ha : dot X U=r*a) :
    C53GraphGeometry.sq (X+(R/r) • U)-C53GraphGeometry.sq (X+U)=R^2-r^2+2*a*(R-r) := by
  have hex (k : ℝ) : C53GraphGeometry.sq (X+k • U)=C53GraphGeometry.sq X+k^2*C53GraphGeometry.sq U+2*k*dot X U := by
    simp only [sq3,dot3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  have h0 : C53GraphGeometry.sq (X+U)=C53GraphGeometry.sq X+C53GraphGeometry.sq U+2*dot X U := by
    simpa using hex 1
  rw [hex (R/r),h0,hu,ha]
  field_simp [hr.ne'] <;> ring

private theorem projection_abs (B E : V3) (e b : ℝ) (he : 0<e)
    (hE : C53GraphGeometry.sq E=e^2) (hb : dot B E=e*b) : b^2≤C53GraphGeometry.sq B := by
  have h := sq_nonneg_raw (B-(b/e) • E)
  have hx : C53GraphGeometry.sq (B-(b/e) • E)=C53GraphGeometry.sq B-b^2 := by
    have h1 : C53GraphGeometry.sq (B-(b/e) • E)=C53GraphGeometry.sq B+(b/e)^2*C53GraphGeometry.sq E-2*(b/e)*dot B E := by
      simp only [sq3,dot3,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
    rw [h1,hE,hb]
    field_simp [he.ne'] <;> ring
  rw [hx] at h
  linarith only [h]

private theorem le_of_sq_le (x y : ℝ) (hy : 0≤y) (h : x^2≤y^2) : x≤y := by
  by_contra! hh
  have hpos := mul_pos (sub_pos.mpr hh) (show 0<x+y by linarith only [hh,hy])
  nlinarith only [h,hpos]

private theorem increment (n p s q : ℝ) (hp : 0<p) (hn : 0≤n)
    (h : n^2-p^2=s*q) : n-p=s*(q/(n+p)) := by
  rw [← mul_div_assoc]
  apply (eq_div_iff (ne_of_gt (add_pos_of_nonneg_of_pos hn hp))).2
  nlinarith only [h]

/-- The ten unordered pairs suffice for a symmetric predicate on Fin 5. -/
private theorem all_distinct_pairs (P : Fin 5 → Fin 5 → Prop)
    (rev : ∀ i j, P i j → P j i)
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h04 : P 0 4)
    (h12 : P 1 2) (h13 : P 1 3) (h14 : P 1 4)
    (h23 : P 2 3) (h24 : P 2 4) (h34 : P 3 4) :
    ∀ i j, i ≠ j → P i j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact h01
  · exact h02
  · exact h03
  · exact h04
  · exact rev 0 1 h01
  · exact False.elim (hij rfl)
  · exact h12
  · exact h13
  · exact h14
  · exact rev 0 2 h02
  · exact rev 1 2 h12
  · exact False.elim (hij rfl)
  · exact h23
  · exact h24
  · exact rev 0 3 h03
  · exact rev 1 3 h13
  · exact rev 2 3 h23
  · exact False.elim (hij rfl)
  · exact h34
  · exact rev 0 4 h04
  · exact rev 1 4 h14
  · exact rev 2 4 h24
  · exact rev 3 4 h34
  · exact False.elim (hij rfl)

/-- The complete exclusion in the labeling of the manuscript. -/
theorem exclude_leaves (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=leaves) : False := by
  obtain ⟨W,D,E,B,z,d,e,c,m,b,hrep,hWD,hWE,hDE,hframe,hB,hz,hd,he,hW,hD,hE,hc,hmD,hb,hstrict1,hstrict2,hbe,hnb,hgain⟩ :=
    C53Lemma15Scalar.actual_gain v hm hg
  have hp := C53FeasibleFamily.positive_at_maximum v.val hm
  let r := fun s : ℝ => Real.sqrt (d^2+s)
  let t := fun s : ℝ => Real.sqrt (e^2-s)
  let DD := fun s : ℝ => (r s/d) • D
  let EE := fun s : ℝ => (t s/e) • E
  let w := fun s : ℝ => triangleTuple W (DD s) (EE s) B
  let V : ℝ → Tuple E3 := fun s i => WithLp.toLp 2 (w s i)
  have hr0 : r 0=d := by simp [r,Real.sqrt_sq hd.le]
  have ht0 : t 0=e := by simp [t,Real.sqrt_sq he.le]
  have hDD0 : DD 0=D := by simp [DD,hr0,hd.ne']
  have hEE0 : EE 0=E := by simp [EE,ht0,he.ne']
  have hw0 : w 0=raw v := by dsimp only [w]; rw [hDD0,hEE0,← hrep]
  have hV0 : V 0=v.val := by
    funext i
    ext k
    change w 0 i k=v.val i k
    rw [hw0] <;> rfl
  have hr : Continuous r := by dsimp [r]; fun_prop
  have ht : Continuous t := by dsimp [t]; fun_prop
  have hDD : Continuous DD := (hr.div_const d).smul continuous_const
  have hEE : Continuous EE := (ht.div_const e).smul continuous_const
  have wcont (i : Fin 5) : Continuous (fun s => w s i) := by
    fin_cases i
    · change Continuous (fun _ : ℝ => -(2:ℝ) • W)
      exact continuous_const
    · change Continuous (fun s : ℝ => W-B+DD s)
      exact continuous_const.add hDD
    · change Continuous (fun s : ℝ => W-B-DD s)
      exact continuous_const.sub hDD
    · change Continuous (fun s : ℝ => B+EE s)
      exact continuous_const.add hEE
    · change Continuous (fun s : ℝ => B-EE s)
      exact continuous_const.sub hEE
  have single (s : ℝ) (i : Fin 5) : ‖V s i‖^2=C53GraphGeometry.sq (w s i) := norm_sq_raw _
  have pair (s : ℝ) (i j : Fin 5) : ‖V s i+V s j‖^2=C53GraphGeometry.sq (w s i+w s j) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [V,C53GraphGeometry.sq,dot,pow_two]
  have htotal (s : ℝ) : total (V s)=0 := by
    have hz : (∑ i, w s i)=0 := by
      rw [sum5]
      funext k
      change (-(2:ℝ) * W k) +
        ((W k-B k+DD s k)+((W k-B k-DD s k)+((B k+EE s k)+(B k-EE s k)))) = 0
      ring
    ext k
    have hh := congrFun hz k
    change (∑ i : Fin 5,V s i) k=0
    simpa [V,sum5,Pi.add_apply,Pi.zero_apply] using hh
  have fixed0 (s : ℝ) : V s 0=v.val 0 := by rw [← hV0] <;> rfl
  have hrad : ∀ᶠ s in 𝓝 (0:ℝ), 0<d^2+s ∧ 0<e^2-s ∧ b<t s ∧ -b<t s := by
    have h1 : ContinuousAt (fun s : ℝ => d^2+s) 0 := by fun_prop
    have h2 : ContinuousAt (fun s : ℝ => e^2-s) 0 := by fun_prop
    have h1p : 0<d^2+(0:ℝ) := by nlinarith only [sq_pos_of_pos hd]
    have h2p : 0<e^2-(0:ℝ) := by nlinarith only [sq_pos_of_pos he]
    have h3p : b<t 0 := by rwa [ht0]
    have h4p : -b<t 0 := by rwa [ht0]
    filter_upwards [h1.tendsto.eventually (Ioi_mem_nhds h1p),h2.tendsto.eventually (Ioi_mem_nhds h2p),
      ht.continuousAt.tendsto.eventually (Ioi_mem_nhds h3p),ht.continuousAt.tendsto.eventually (Ioi_mem_nhds h4p)] with s h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  have radial_squares (s : ℝ) (hs1 : 0<d^2+s) (hs2 : 0<e^2-s) :
      (r s)^2=d^2+s ∧ (t s)^2=e^2-s := ⟨Real.sq_sqrt hs1.le,Real.sq_sqrt hs2.le⟩
  have active_cross (s : ℝ) (hs1 : 0<d^2+s) (hs2 : 0<e^2-s) :
      C53GraphGeometry.sq (w s 1+w s 3)=1 ∧ C53GraphGeometry.sq (w s 1+w s 4)=1 ∧
      C53GraphGeometry.sq (w s 2+w s 3)=1 ∧ C53GraphGeometry.sq (w s 2+w s 4)=1 := by
    obtain ⟨hr2,ht2⟩ := radial_squares s hs1 hs2
    have hD' : C53GraphGeometry.sq (DD s)=(r s)^2 := by
      dsimp only [DD]; rw [sq_scale,hD]; field_simp [hd.ne'] <;> ring
    have hE' : C53GraphGeometry.sq (EE s)=(t s)^2 := by
      dsimp only [EE]; rw [sq_scale,hE]; field_simp [he.ne'] <;> ring
    have hWD' : dot W (DD s)=0 := by simp [DD,dot_scale,hWD]
    have hWE' : dot W (EE s)=0 := by simp [EE,dot_scale,hWE]
    have hDE' : dot (DD s) (EE s)=0 := by simp [DD,EE,dot_scale,dot_scale_left,hDE]
    have hf : C53GraphGeometry.sq W+C53GraphGeometry.sq (DD s)+C53GraphGeometry.sq (EE s)=1 := by
      rw [hD',hE',hr2,ht2]
      rw [hD,hE] at hframe
      linarith only [hframe]
    obtain ⟨h13,h14,h23,h24⟩ := four_cross_frame_converse W (DD s) (EE s) hWD' hWE' hDE' hf
    have a13 : w s 1+w s 3=W+DD s+EE s := by dsimp [w,triangleTuple]; abel
    have a14 : w s 1+w s 4=W+DD s-EE s := by dsimp [w,triangleTuple]; abel
    have a23 : w s 2+w s 3=W-DD s+EE s := by dsimp [w,triangleTuple]; abel
    have a24 : w s 2+w s 4=W-DD s-EE s := by dsimp [w,triangleTuple]; abel
    exact ⟨by rw [a13,h13],by rw [a14,h14],by rw [a23,h23],by rw [a24,h24]⟩
  have fixed12 (s : ℝ) : w s 1+w s 2=w 0 1+w 0 2 := by dsimp [w,triangleTuple]; abel
  have fixed34 (s : ℝ) : w s 3+w s 4=w 0 3+w 0 4 := by dsimp [w,triangleTuple]; abel
  -- Squared-norm differences, for both moving radii and both signs.
  have h1proj : dot (W-B) D=d*(-m*d) := by
    simp only [dot3,Pi.sub_apply] at hWD hmD ⊢
    nlinarith only [hWD,hmD]
  have h2proj : dot (W-B) (-D)=d*(m*d) := by
    simp only [dot3,Pi.sub_apply,Pi.neg_apply] at hWD hmD ⊢
    nlinarith only [hWD,hmD]
  have h3proj : dot B E=e*b := hb
  have h4proj : dot B (-E)=e*(-b) := by
    simp only [dot3,Pi.neg_apply] at hb ⊢; nlinarith only [hb]
  have h03proj : dot (B-(2:ℝ) • W) E=e*b := by
    simp only [dot3,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hWE hb ⊢
    nlinarith only [hWE,hb]
  have h04proj : dot (B-(2:ℝ) • W) (-E)=e*(-b) := by
    simp only [dot3,Pi.neg_apply] at h03proj ⊢; nlinarith only [h03proj]
  have hDn : C53GraphGeometry.sq (-D)=d^2 := by
    simpa only [C53GraphGeometry.sq,dot,Pi.neg_apply,neg_mul_neg] using hD
  have hEn : C53GraphGeometry.sq (-E)=e^2 := by
    simpa only [C53GraphGeometry.sq,dot,Pi.neg_apply,neg_mul_neg] using hE
  have diff1 (s : ℝ) : C53GraphGeometry.sq (w s 1)-C53GraphGeometry.sq (w 0 1)=(r s)^2-d^2-2*m*d*(r s-d) := by
    have h := radial_change (W-B) D d (r s) (-m*d) hd hD h1proj
    rw [show w s 1=W-B+(r s/d) • D by rfl,show w 0 1=W-B+D by rw [hw0,hrep] <;> rfl]
    nlinarith only [h]
  have diff2 (s : ℝ) : C53GraphGeometry.sq (w s 2)-C53GraphGeometry.sq (w 0 2)=(r s)^2-d^2+2*m*d*(r s-d) := by
    have h := radial_change (W-B) (-D) d (r s) (m*d) hd hDn h2proj
    rw [show w s 2=W-B+(r s/d) • (-D) by change W-B-(r s/d) • D=W-B+(r s/d) • (-D); rw [smul_neg,sub_eq_add_neg],
      show w 0 2=W-B+(-D) by rw [hw0,hrep] <;> simp [triangleTuple,sub_eq_add_neg]]
    nlinarith only [h]
  have diff3 (s : ℝ) : C53GraphGeometry.sq (w s 3)-C53GraphGeometry.sq (w 0 3)=(t s)^2-e^2+2*b*(t s-e) := by
    have h := radial_change B E e (t s) b he hE h3proj
    rw [show w s 3=B+(t s/e) • E by rfl,show w 0 3=B+E by rw [hw0,hrep] <;> rfl]
    nlinarith only [h]
  have diff4 (s : ℝ) : C53GraphGeometry.sq (w s 4)-C53GraphGeometry.sq (w 0 4)=(t s)^2-e^2-2*b*(t s-e) := by
    have h := radial_change B (-E) e (t s) (-b) he hEn h4proj
    rw [show w s 4=B+(t s/e) • (-E) by change B-(t s/e) • E=B+(t s/e) • (-E); rw [smul_neg,sub_eq_add_neg],
      show w 0 4=B+(-E) by rw [hw0,hrep] <;> simp [triangleTuple,sub_eq_add_neg]]
    nlinarith only [h]
  have diff03 (s : ℝ) : C53GraphGeometry.sq (w s 0+w s 3)-C53GraphGeometry.sq (w 0 0+w 0 3)=(t s)^2-e^2+2*b*(t s-e) := by
    have h := radial_change (B-(2:ℝ) • W) E e (t s) b he hE h03proj
    have a : w s 0+w s 3=B-(2:ℝ) • W+(t s/e) • E := by
      funext k
      change -(2:ℝ)*W k+(B k+(t s/e)*E k)=B k-2*W k+(t s/e)*E k
      ring
    have a0 : w 0 0+w 0 3=B-(2:ℝ) • W+E := by
      rw [hw0,hrep]
      funext k
      change -(2:ℝ)*W k+(B k+E k)=B k-2*W k+E k
      ring
    rw [a,a0]; nlinarith only [h]
  have diff04 (s : ℝ) : C53GraphGeometry.sq (w s 0+w s 4)-C53GraphGeometry.sq (w 0 0+w 0 4)=(t s)^2-e^2-2*b*(t s-e) := by
    have h := radial_change (B-(2:ℝ) • W) (-E) e (t s) (-b) he hEn h04proj
    have a : w s 0+w s 4=B-(2:ℝ) • W+(t s/e) • (-E) := by
      funext k
      change -(2:ℝ)*W k+(B k-(t s/e)*E k)=B k-2*W k+(t s/e)*(-E k)
      ring
    have a0 : w 0 0+w 0 4=B-(2:ℝ) • W+(-E) := by
      rw [hw0,hrep]
      funext k
      change -(2:ℝ)*W k+(B k-E k)=B k-2*W k+(-E k)
      ring
    rw [a,a0]; nlinarith only [h]
  have hright : ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, 0<s ∧ 0<d^2+s ∧ 0<e^2-s ∧ b<t s ∧ -b<t s := by
    filter_upwards [hrad.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, s∈Set.Ioi (0:ℝ))] with s hs hp
    exact ⟨hp,hs⟩
  have decrease (s : ℝ) (hs : 0<s) (hs2 : 0<e^2-s) (hbt : b<t s) (hnbt : -b<t s) :
      (t s)^2-e^2+2*b*(t s-e)≤0 ∧ (t s)^2-e^2-2*b*(t s-e)≤0 := by
    have ht2 : (t s)^2=e^2-s := Real.sq_sqrt hs2.le
    have hte : t s<e := by
      by_contra! hn
      have hprod := mul_nonneg (sub_nonneg.mpr hn) (show 0≤t s+e by exact add_nonneg (Real.sqrt_nonneg _) he.le)
      nlinarith only [hprod,ht2,hs]
    have hplus := mul_nonneg (sub_nonneg.mpr hte.le) (show 0≤e+t s+2*b by linarith only [hte,hnbt])
    have hminus := mul_nonneg (sub_nonneg.mpr hte.le) (show 0≤e+t s-2*b by linarith only [hte,hbt])
    exact ⟨by nlinarith only [hplus],by nlinarith only [hminus]⟩
  have single_strict (i : Fin 5) (h : ‖v.val i‖<1) : ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, ‖V s i‖≤1 := by
    have hb0 : C53GraphGeometry.sq (w 0 i)<1 := by rw [← single,hV0]; exact sq_strict _ h
    have hh := strict_constraint_persists _ (continuous_sq _ (wcont i)).continuousAt hb0
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with s hs
    exact norm_bound _ (by rw [single]; exact hs.le)
  have single0 : ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, ‖V s 0‖≤1 := Filter.Eventually.of_forall (fun s => by rw [fixed0]; exact hm.1.2.1 0)
  have single3 : ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, ‖V s 3‖≤1 := by
    filter_upwards [hright] with s hs
    obtain ⟨hs,_,hs2,hbt,hnbt⟩ := hs
    have h := (decrease s hs hs2 hbt hnbt).1
    have h0 : C53GraphGeometry.sq (w 0 3)≤1 := by rw [← single,hV0]; exact sq_bound _ (hm.1.2.1 3)
    exact norm_bound _ (by rw [single]; linarith only [h,h0,diff3 s])
  have single4 : ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, ‖V s 4‖≤1 := by
    filter_upwards [hright] with s hs
    obtain ⟨hs,_,hs2,hbt,hnbt⟩ := hs
    have h := (decrease s hs hs2 hbt hnbt).2
    have h0 : C53GraphGeometry.sq (w 0 4)≤1 := by rw [← single,hV0]; exact sq_bound _ (hm.1.2.1 4)
    exact norm_bound _ (by rw [single]; linarith only [h,h0,diff4 s])
  have pair_strict (i j : Fin 5) (h : actualGraph v i j=true) : ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, ‖V s i+V s j‖≤1 := by
    have hs := slack_positive v hm.1 i j h
    have h0 : C53GraphGeometry.sq (w 0 i+w 0 j)<1 := by
      rw [← pair,hV0]
      unfold C53Slack.delta at hs
      linarith only [hs]
    have hh := strict_constraint_persists _ (continuous_sq _ ((wcont i).add (wcont j))).continuousAt h0
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with s hs
    exact norm_bound _ (by rw [pair]; exact hs.le)
  have pair_fixed (i j : Fin 5) (hij : i≠j) (h : ∀ s, w s i+w s j=w 0 i+w 0 j) :
      ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, ‖V s i+V s j‖≤1 := by
    exact Filter.Eventually.of_forall (fun s => norm_bound _ (by rw [pair,h s,← pair,hV0]; exact sq_bound _ (hm.1.2.2 i j hij)))
  have pair_cross (i j : Fin 5) (h : ∀ s, 0<d^2+s → 0<e^2-s → C53GraphGeometry.sq (w s i+w s j)=1) :
      ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, ‖V s i+V s j‖≤1 := by
    filter_upwards [hright] with s hs
    exact norm_bound _ (by rw [pair,h s hs.2.1 hs.2.2.1] <;> norm_num)
  have pair_decrease (i j : Fin 5) (hij : i≠j) (a : ℝ) (ha : a=b ∨ a= -b)
      (h : ∀ s, C53GraphGeometry.sq (w s i+w s j)-C53GraphGeometry.sq (w 0 i+w 0 j)=(t s)^2-e^2+2*a*(t s-e)) :
      ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, ‖V s i+V s j‖≤1 := by
    filter_upwards [hright] with s hs
    obtain ⟨hs,_,hs2,hbt,hnbt⟩ := hs
    obtain ⟨hplus,hminus⟩ := decrease s hs hs2 hbt hnbt
    have h0 : C53GraphGeometry.sq (w 0 i+w 0 j)≤1 := by rw [← pair,hV0]; exact sq_bound _ (hm.1.2.2 i j hij)
    have hx := h s
    apply norm_bound
    rw [pair]
    rcases ha with ha|ha
    · rw [ha] at hx; linarith only [hx,h0,hplus]
    · rw [ha] at hx; nlinarith only [hx,h0,hminus]
  have p01 := pair_strict 0 1 (by rw [hg]; decide)
  have p02 := pair_strict 0 2 (by rw [hg]; decide)
  have p12 := pair_fixed 1 2 (by decide) fixed12
  have p34 := pair_fixed 3 4 (by decide) fixed34
  have p13 := pair_cross 1 3 (fun s h1 h2 => (active_cross s h1 h2).1)
  have p14 := pair_cross 1 4 (fun s h1 h2 => (active_cross s h1 h2).2.1)
  have p23 := pair_cross 2 3 (fun s h1 h2 => (active_cross s h1 h2).2.2.1)
  have p24 := pair_cross 2 4 (fun s h1 h2 => (active_cross s h1 h2).2.2.2)
  have p03 := pair_decrease 0 3 (by decide) b (Or.inl rfl) (fun s => by rw [diff03])
  have p04 := pair_decrease 0 4 (by decide) (-b) (Or.inr rfl) (fun s => by rw [diff04] <;> ring)
  have singles : ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, ∀ i, ‖V s i‖≤1 := by
    apply Filter.eventually_all.2
    intro i
    fin_cases i
    · exact single0
    · exact single_strict 1 hstrict1
    · exact single_strict 2 hstrict2
    · exact single3
    · exact single4
  have pairs : ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, ∀ i j, i≠j → ‖V s i+V s j‖≤1 := by
    filter_upwards [p01,p02,p03,p04,p12,p13,p14,p23,p24,p34] with s h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    exact all_distinct_pairs (fun i j => ‖V s i+V s j‖≤1)
      (fun i j h => by rwa [add_comm (V s j) (V s i)])
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  have feasible : ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, V s∈zeroBody := by
    filter_upwards [singles,pairs] with s hs hp
    exact ⟨htotal s,hs,hp⟩
  -- The rationalized first increments have a continuous coefficient at zero.
  let n := fun (i : Fin 5) (s : ℝ) => ‖V s i‖
  let l := fun i : Fin 5 => ‖v.val i‖
  have hlpos (i : Fin 5) : 0<l i := hp i
  have hn0 (i : Fin 5) : n i 0=l i := by dsimp [n,l]; rw [hV0]
  have hncont (i : Fin 5) : Continuous (n i) := by
    have h : n i=(fun s => Real.sqrt (C53GraphGeometry.sq (w s i))) := by
      funext s
      dsimp only [n]
      rw [← single,Real.sqrt_sq (norm_nonneg _)]
    rw [h]
    exact Real.continuous_sqrt.comp (continuous_sq _ (wcont i))
  let q1 := fun s => (1-2*m*d/(r s+d))/(n 1 s+l 1)
  let q2 := fun s => (1+2*m*d/(r s+d))/(n 2 s+l 2)
  let q3 := fun s => (-1-2*b/(t s+e))/(n 3 s+l 3)
  let q4 := fun s => (-1+2*b/(t s+e))/(n 4 s+l 4)
  let Q := fun s => q1 s+q2 s+q3 s+q4 s
  have hrd : ContinuousAt (fun s => r s+d) 0 := hr.continuousAt.add continuousAt_const
  have hte : ContinuousAt (fun s => t s+e) 0 := ht.continuousAt.add continuousAt_const
  have hrd0 : r 0+d≠0 := by rw [hr0]; exact ne_of_gt (add_pos hd hd)
  have hte0 : t 0+e≠0 := by rw [ht0]; exact ne_of_gt (add_pos he he)
  have hnadd (i : Fin 5) : ContinuousAt (fun s => n i s+l i) 0 := (hncont i).continuousAt.add continuousAt_const
  have hnadd0 (i : Fin 5) : n i 0+l i≠0 := by rw [hn0]; exact ne_of_gt (add_pos (hp i) (hp i))
  have hmdc : ContinuousAt (fun s => 2*m*d/(r s+d)) 0 := continuousAt_const.div hrd hrd0
  have hbc : ContinuousAt (fun s => 2*b/(t s+e)) 0 := continuousAt_const.div hte hte0
  have hq1 : ContinuousAt q1 0 := (continuousAt_const.sub hmdc).div (hnadd 1) (hnadd0 1)
  have hq2 : ContinuousAt q2 0 := (continuousAt_const.add hmdc).div (hnadd 2) (hnadd0 2)
  have hq3 : ContinuousAt q3 0 := (continuousAt_const.sub hbc).div (hnadd 3) (hnadd0 3)
  have hq4 : ContinuousAt q4 0 := (continuousAt_const.add hbc).div (hnadd 4) (hnadd0 4)
  have hQ : ContinuousAt Q 0 := ((hq1.add hq2).add hq3).add hq4
  have hq10 : q1 0=(1-m)/(2*l 1) := by
    dsimp only [q1]; rw [hr0,hn0]; field_simp [hd.ne', (hlpos 1).ne', ne_of_gt (add_pos hd hd), ne_of_gt (add_pos (hlpos 1) (hlpos 1))] <;> ring
  have hq20 : q2 0=(1+m)/(2*l 2) := by
    dsimp only [q2]; rw [hr0,hn0]; field_simp [hd.ne', (hlpos 2).ne', ne_of_gt (add_pos hd hd), ne_of_gt (add_pos (hlpos 2) (hlpos 2))] <;> ring
  have hq30 : q3 0= -(e+b)/(2*e*l 3) := by
    dsimp only [q3]; rw [ht0,hn0]; field_simp [he.ne', (hlpos 3).ne', ne_of_gt (add_pos he he), ne_of_gt (add_pos (hlpos 3) (hlpos 3))] <;> ring
  have hq40 : q4 0= -(e-b)/(2*e*l 4) := by
    dsimp only [q4]; rw [ht0,hn0]; field_simp [he.ne', (hlpos 4).ne', ne_of_gt (add_pos he he), ne_of_gt (add_pos (hlpos 4) (hlpos 4))] <;> ring
  have hproj := projection_abs B E e b he hE hb
  have hl3 : (l 3)^2=C53GraphGeometry.sq B+e^2+2*e*b := by
    have h := normraw v 3
    rw [hrep] at h
    change C53GraphGeometry.sq (B+E)=(l 3)^2 at h
    simp only [sq3,dot3,Pi.add_apply] at h hproj hE hb ⊢
    nlinarith only [h,hE,hb]
  have hl4 : (l 4)^2=C53GraphGeometry.sq B+e^2-2*e*b := by
    have h := normraw v 4
    rw [hrep] at h
    change C53GraphGeometry.sq (B-E)=(l 4)^2 at h
    simp only [sq3,dot3,Pi.sub_apply] at h hE hb ⊢
    nlinarith only [h,hE,hb]
  have h3 : e+b≤l 3 := le_of_sq_le _ _ (hp 3).le (by nlinarith only [hl3,hproj])
  have h4 : e-b≤l 4 := le_of_sq_le _ _ (hp 4).le (by nlinarith only [hl4,hproj])
  have h3' : (e+b)/l 3≤1 := (div_le_iff₀ (hp 3)).2 (by simpa using h3)
  have h4' : (e-b)/l 4≤1 := (div_le_iff₀ (hp 4)).2 (by simpa using h4)
  have hsum : ((e+b)/l 3+(e-b)/l 4)/(2*e)≤1/e := by
    apply (div_le_iff₀ (show 0<2*e by positivity)).2
    rw [show (1/e)*(2*e)=2 by field_simp [he.ne']]
    linarith only [h3',h4']
  have hQ0 : 0<Q 0 := by
    dsimp only [Q]; rw [hq10,hq20,hq30,hq40]
    have hrewrite : (1-m)/(2*l 1)+(1+m)/(2*l 2)+ -(e+b)/(2*e*l 3)+ -(e-b)/(2*e*l 4)=
        ((1-m)/l 1+(1+m)/l 2)/2-((e+b)/l 3+(e-b)/l 4)/(2*e) := by
      field_simp [he.ne',(hlpos 1).ne',(hlpos 2).ne',(hlpos 3).ne',(hlpos 4).ne'] <;> ring
    rw [hrewrite]
    change 2/e<(1-m)/l 1+(1+m)/l 2 at hgain
    have hhalf : 1/e < ((1-m)/l 1+(1+m)/l 2)/2 := by
      apply (lt_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).2
      calc
        (1/e)*2 = 2/e := by simp only [div_eq_mul_inv]; ring
        _ < (1-m)/l 1+(1+m)/l 2 := hgain
    exact sub_pos.mpr (lt_of_le_of_lt hsum hhalf)
  have hQpos : ∀ᶠ s in 𝓝 (0:ℝ), 0<Q s := hQ.tendsto.eventually (Ioi_mem_nhds hQ0)
  have hall : ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, False := by
    filter_upwards [feasible,hright,hQpos.filter_mono nhdsWithin_le_nhds] with s hfeas hs hpos
    obtain ⟨hs,hs1,hs2,_,_⟩ := hs
    obtain ⟨hr2,ht2⟩ := radial_squares s hs1 hs2
    have hrd' : r s+d≠0 := ne_of_gt (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hd)
    have hte' : t s+e≠0 := ne_of_gt (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) he)
    have hrdiff : r s-d=s/(r s+d) := (eq_div_iff hrd').2 (by nlinarith only [hr2])
    have htdiff : t s-e= -s/(t s+e) := (eq_div_iff hte').2 (by nlinarith only [ht2])
    have hsq1 : (n 1 s)^2-(l 1)^2=s*(1-2*m*d/(r s+d)) := by
      have h := diff1 s
      rw [← single s 1,← single 0 1,hV0,hr2,hrdiff] at h
      change (n 1 s)^2-(l 1)^2=_ at h
      rw [h]; field_simp [hrd'] <;> ring
    have hsq2 : (n 2 s)^2-(l 2)^2=s*(1+2*m*d/(r s+d)) := by
      have h := diff2 s
      rw [← single s 2,← single 0 2,hV0,hr2,hrdiff] at h
      change (n 2 s)^2-(l 2)^2=_ at h
      rw [h]; field_simp [hrd'] <;> ring
    have hsq3 : (n 3 s)^2-(l 3)^2=s*(-1-2*b/(t s+e)) := by
      have h := diff3 s
      rw [← single s 3,← single 0 3,hV0,ht2,htdiff] at h
      change (n 3 s)^2-(l 3)^2=_ at h
      rw [h]; field_simp [hte'] <;> ring
    have hsq4 : (n 4 s)^2-(l 4)^2=s*(-1+2*b/(t s+e)) := by
      have h := diff4 s
      rw [← single s 4,← single 0 4,hV0,ht2,htdiff] at h
      change (n 4 s)^2-(l 4)^2=_ at h
      rw [h]; field_simp [hte'] <;> ring
    have hinc1 : n 1 s-l 1=s*q1 s := increment _ _ _ _ (hp 1) (norm_nonneg _) hsq1
    have hinc2 : n 2 s-l 2=s*q2 s := increment _ _ _ _ (hp 2) (norm_nonneg _) hsq2
    have hinc3 : n 3 s-l 3=s*q3 s := increment _ _ _ _ (hp 3) (norm_nonneg _) hsq3
    have hinc4 : n 4 s-l 4=s*q4 s := increment _ _ _ _ (hp 4) (norm_nonneg _) hsq4
    have hmax := hm.2 (V s) hfeas
    simp only [lengthSum,sum5,fixed0] at hmax
    change l 0+(n 1 s+(n 2 s+(n 3 s+n 4 s)))≤l 0+(l 1+(l 2+(l 3+l 4))) at hmax
    have hproduct := mul_pos hs hpos
    change 0<s*(q1 s+q2 s+q3 s+q4 s) at hproduct
    nlinarith only [hinc1,hinc2,hinc3,hinc4,hmax,hproduct]
  obtain ⟨s,hs⟩ := hall.exists
  exact hs

#print axioms radial_change
#print axioms exclude_leaves
end C53Lemma15End
