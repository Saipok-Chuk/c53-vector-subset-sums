import C53Lemma16Stress
import C53Lemma15Stationarity
import C53Lemma13Circle
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Lemma 16, final spherical variation. Use the paper's two tangent
circles with rational parametrization and exact symmetric second differences. -/
open scoped BigOperators Topology
open Filter Set
noncomputable section
namespace C53Lemma16End
open C53Reduction C53Existence C53KKT C53GraphLift C53ExactGraphInputs
open C53GraphGeometry C53GraphArcs C53ActualGraphFrames
open C53Lemma16Stress
abbrev Z := ZeroSum E3
set_option maxHeartbeats 16000000
set_option autoImplicit false

private theorem sum5 {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    (∑ i, f i) = f 0+(f 1+(f 2+(f 3+f 4))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;> rfl

private theorem sum4 {A : Type*} [AddCommMonoid A] (f : Fin 4 → A) :
    (∑ i, f i) = f 0+(f 1+(f 2+f 3)) := by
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

private theorem sq_neg_raw (x : V3) : C53GraphGeometry.sq (-x)=C53GraphGeometry.sq x := by
  simp only [sq3,Pi.neg_apply]; ring

/-- Choose one tangent, then use the cross product for the other.
The last identity is the tangent-plane projection formula. -/
theorem tangent_basis (U : V3) (hU : C53GraphGeometry.sq U=1) :
    ∃ b c : V3, C53GraphGeometry.sq b=1 ∧ C53GraphGeometry.sq c=1 ∧
      dot U b=0 ∧ dot U c=0 ∧
      ∀ X : V3, (dot b X)^2+(dot c X)^2=C53GraphGeometry.sq X-(dot U X)^2 := by
  have hbex : ∃ b : V3, C53GraphGeometry.sq b=1 ∧ dot U b=0 := by
    by_cases h : U 0=0 ∧ U 1=0
    · refine ⟨![1,0,0], ?_, ?_⟩
      · norm_num [sq3]
      · simp [dot3,h.1]
    · let a := Real.sqrt ((U 0)^2+(U 1)^2)
      have ha : 0<a := by
        apply Real.sqrt_pos.2
        by_cases h0 : U 0=0
        · have h1 : U 1≠0 := fun he => h ⟨h0,he⟩
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      have ha2 : a^2=(U 0)^2+(U 1)^2 := Real.sq_sqrt (by positivity)
      let b : V3 := ![-U 1/a,U 0/a,0]
      refine ⟨b,?_,?_⟩
      · simp [b,sq3]
        field_simp [ha.ne']
        nlinarith only [ha2]
      · simp [b,dot3]
        field_simp [ha.ne'] <;> ring
  obtain ⟨b,hb,hUb⟩ := hbex
  let c := C53Lemma13Circle.J U b 1
  have hbu : dot b U=0 := by rw [dot_symm,hUb]
  obtain ⟨hc,_,hcu,_⟩ := C53Lemma13Circle.quarter_turn U b U 1 (by norm_num) (by simpa using hU) hbu
  have huc : dot U c=0 := by rw [dot_symm]; exact hcu
  refine ⟨b,c,hb,hc.trans hb,hUb,huc,?_⟩
  intro X
  have h := (C53Lemma13Circle.quarter_turn U b X 1 (by norm_num) (by simpa using hU) hbu).2.2.2
  change (dot c X)^2=C53GraphGeometry.sq b*(C53GraphGeometry.sq X-(dot U X)^2/(1:ℝ)^2)-(dot b X)^2 at h
  rw [hb] at h
  norm_num at h
  linarith only [h]

/-- The original stationarity in B, projected onto any direction T.
The cross-pair terms cancel, leaving only the 04 multiplier. -/
theorem radial_stationarity (v : Z) (hg : actualGraph v=tail) (d : TailData v) (T : V3) :
    -dot (raw v 1) T/‖v.val 1‖-dot (raw v 2) T/‖v.val 2‖+
      dot (raw v 3) T/‖v.val 3‖+dot (raw v 4) T/‖v.val 4‖ =
      (d.η 0+d.η 4-d.τ*d.l 0*d.l 4)*dot (raw v 0+raw v 4) T := by
  let f := fun i => dot (raw v i) T
  let R := fun i : Fin 5 => 1/‖v.val i‖
  let w := C53Lemma15Stationarity.weight d.l d.η d.τ
  obtain ⟨hf,hk⟩ := C53Lemma15Stationarity.projected_sums v d.l T d.kernel
  have hz (i j : Fin 5) (h : tail i j=true) : w i j=0 := by
    have he := d.inactive_eq i j (by rw [hg]; exact h)
    change d.η i+d.η j-d.τ*d.l i*d.l j=0
    linarith only [he]
  have sym (i j : Fin 5) : w i j=w j i := by
    dsimp [w,C53Lemma15Stationarity.weight]; ring
  have z01 := hz 0 1 (by decide)
  have z02 := hz 0 2 (by decide)
  have z03 := hz 0 3 (by decide)
  have z12 := hz 1 2 (by decide)
  have z34 := hz 3 4 (by decide)
  have g1 := C53Lemma15Stationarity.balance d.l d.η d.σ R f d.τ d.centered hf hk d.reciprocal 1
  change (d.σ 1-R 1)*f 1+(∑ j,w 1 j*(f 1+f j))-2*w 1 1*f 1=∑ j,d.η j*f j at g1
  simp only [sum5,d.sigma1] at g1
  have g2 := C53Lemma15Stationarity.balance d.l d.η d.σ R f d.τ d.centered hf hk d.reciprocal 2
  change (d.σ 2-R 2)*f 2+(∑ j,w 2 j*(f 2+f j))-2*w 2 2*f 2=∑ j,d.η j*f j at g2
  simp only [sum5,d.sigma2] at g2
  have g3 := C53Lemma15Stationarity.balance d.l d.η d.σ R f d.τ d.centered hf hk d.reciprocal 3
  change (d.σ 3-R 3)*f 3+(∑ j,w 3 j*(f 3+f j))-2*w 3 3*f 3=∑ j,d.η j*f j at g3
  simp only [sum5,d.sigma3] at g3
  have g4 := C53Lemma15Stationarity.balance d.l d.η d.σ R f d.τ d.centered hf hk d.reciprocal 4
  change (d.σ 4-R 4)*f 4+(∑ j,w 4 j*(f 4+f j))-2*w 4 4*f 4=∑ j,d.η j*f j at g4
  simp only [sum5,d.sigma4] at g4
  rw [sym 1 0,z01,z12] at g1
  rw [sym 2 0,z02,sym 2 1,z12] at g2
  rw [sym 3 0,z03,sym 3 1,sym 3 2,z34] at g3
  rw [sym 4 0,sym 4 1,sym 4 2,sym 4 3,z34] at g4
  have hsum : -R 1*f 1-R 2*f 2+R 3*f 3+R 4*f 4=w 0 4*(f 0+f 4) := by
    linear_combination g1+g2-g3-g4
  have hd : dot (raw v 0+raw v 4) T=f 0+f 4 := by
    simp only [f,dot3,Pi.add_apply]; ring
  rw [hd]
  change -f 1/‖v.val 1‖-f 2/‖v.val 2‖+f 3/‖v.val 3‖+f 4/‖v.val 4‖=w 0 4*(f 0+f 4)
  calc
    _ = -R 1*f 1-R 2*f 2+R 3*f 3+R 4*f 4 := by simp only [R,div_eq_mul_inv,one_mul]; ring
    _ = _ := hsum

/-- Four moving lengths: symmetric differences give the angular curvature. -/
theorem four_curvature (n : Fin 4 → ℝ → ℝ) (p a j : Fin 4 → ℝ)
    (hp : ∀ i, 0<p i) (hn : ∀ i, n i 0=p i) (hnn : ∀ i s, 0≤n i s)
    (hc : ∀ i, ContinuousAt (n i) 0)
    (he : ∀ i s, (n i s)^2=(p i)^2+4*s*(s*a i-j i)/(1+s^2))
    (hm : ∀ᶠ s in 𝓝 (0:ℝ), (∑ i,n i s)≤∑ i,p i) :
    (∑ i : Fin 4, (a i/p i-(j i)^2/(p i)^3))≤0 := by
  let R := fun i => C53Lemma13Circle.rem (n i) (p i) (a i) (j i)
  have hR (i : Fin 4) : ContinuousAt (R i) 0 := C53Lemma13Circle.rem_continuous _ _ _ _ (hp i) (hn i) (hc i)
  have hnegc : ContinuousAt (fun s : ℝ => -s) 0 := continuous_neg.continuousAt
  have hneg : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using hnegc.tendsto
  have hmneg := hneg.eventually hm
  change ∀ᶠ s in 𝓝 (0:ℝ), (∑ i,n i (-s))≤∑ i,p i at hmneg
  let Q := fun s : ℝ =>
    (R 0 s+R 0 (-s))+((R 1 s+R 1 (-s))+((R 2 s+R 2 (-s))+(R 3 s+R 3 (-s))))
  have hRn (i : Fin 4) : ContinuousAt (fun s : ℝ => R i (-s)) 0 := by
    have hi : ContinuousAt (R i) (-(0:ℝ)) := by simpa only [neg_zero] using hR i
    exact hi.comp hnegc
  have hQ : ContinuousAt Q 0 := by
    exact ((hR 0).add (hRn 0)).add (((hR 1).add (hRn 1)).add (((hR 2).add (hRn 2)).add ((hR 3).add (hRn 3))))
  by_contra! hbad
  have hr0 (i : Fin 4) : R i 0=2*(a i/p i-(j i)^2/(p i)^3) :=
    C53Lemma13Circle.rem_zero _ _ _ _ (hp i) (hn i)
  have hQ0 : 0<Q 0 := by
    have hQeq : Q 0 = 4*(∑ i : Fin 4, (a i/p i-(j i)^2/(p i)^3)) := by
      rw [sum4 (fun i : Fin 4 => a i/p i-(j i)^2/(p i)^3)]
      change (R 0 0+R 0 (-0))+((R 1 0+R 1 (-0))+((R 2 0+R 2 (-0))+(R 3 0+R 3 (-0))))=_
      simp only [neg_zero,hr0] <;> ring
    rw [hQeq]
    exact mul_pos (by norm_num) hbad
  have hpos := hQ.tendsto.eventually (Ioi_mem_nhds hQ0)
  have hall : ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, False := by
    filter_upwards [hpos.filter_mono nhdsWithin_le_nhds,hm.filter_mono nhdsWithin_le_nhds,
      hmneg.filter_mono nhdsWithin_le_nhds,(self_mem_nhdsWithin : ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0,s∈Set.Ioi (0:ℝ))] with s hs h1 h2 hsp
    change 0<Q s at hs
    change 0<s at hsp
    have hprod := mul_pos (sq_pos_of_pos hsp) hs
    have hex (i : Fin 4) (t : ℝ) : n i t=p i-(2*j i/p i)*t+t^2*R i t :=
      C53Lemma13Circle.moving_expansion _ _ _ _ (hp i) (hnn i) (he i) t
    have e0 := hex 0 s
    have e1 := hex 1 s
    have e2 := hex 2 s
    have e3 := hex 3 s
    have f0 := hex 0 (-s)
    have f1 := hex 1 (-s)
    have f2 := hex 2 (-s)
    have f3 := hex 3 (-s)
    let P : ℝ := p 0+(p 1+(p 2+p 3))
    let N := fun t : ℝ => n 0 t+(n 1 t+(n 2 t+n 3 t))
    have h1' : N s≤P := by
      change (∑ i : Fin 4,n i s)≤∑ i : Fin 4,p i at h1
      rw [sum4 (fun i : Fin 4 => n i s),sum4 p] at h1
      exact h1
    have h2' : N (-s)≤P := by
      change (∑ i : Fin 4,n i (-s))≤∑ i : Fin 4,p i at h2
      rw [sum4 (fun i : Fin 4 => n i (-s)),sum4 p] at h2
      exact h2
    have hsym : N s+N (-s)=2*P+s^2*Q s := by
      change (n 0 s+(n 1 s+(n 2 s+n 3 s)))+(n 0 (-s)+(n 1 (-s)+(n 2 (-s)+n 3 (-s))))=
        2*P+s^2*((R 0 s+R 0 (-s))+((R 1 s+R 1 (-s))+((R 2 s+R 2 (-s))+(R 3 s+R 3 (-s)))))
      rw [e0,e1,e2,e3,f0,f1,f2,f3]
      dsimp only [P]
      ring
    have hle : 2*P+s^2*Q s≤2*P+0 := by
      calc
        _ = N s+N (-s) := hsym.symm
        _ ≤ P+P := add_le_add h1' h2'
        _ = _ := by ring
    exact (not_le_of_gt hprod) ((add_le_add_iff_left (2*P)).mp hle)
  obtain ⟨s,hs⟩ := hall.exists
  exact hs

/-- The actual sphere centered at E+2W; no feasibility assumption is
added to the exclusion. The four varying lengths use signed vectors
so that all four are translated by the same displacement. -/
theorem actual_tangent_curvature (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=tail) (d : TailData v)
    (U b : V3) (hU : U=d.B-d.E-(2:ℝ) • d.W)
    (hu : C53GraphGeometry.sq U=1) (hb : C53GraphGeometry.sq b=1) (hub : dot U b=0) :
    let X : Fin 4 → V3 := ![-(raw v 1),-(raw v 2),raw v 3,raw v 4]
    let p : Fin 4 → ℝ := ![‖v.val 1‖,‖v.val 2‖,‖v.val 3‖,‖v.val 4‖]
    (∑ i : Fin 4, ((1-dot (X i) U)/p i-(dot (X i) b)^2/(p i)^3))≤0 := by
  let W := d.W
  let D := d.D
  let E := d.E
  let B := d.B
  let BB := fun s : ℝ => E+(2:ℝ) • W+rot U b s
  let w := fun s : ℝ => triangleTuple W D E (BB s)
  let V : ℝ → Tuple E3 := fun s i => WithLp.toLp 2 (w s i)
  have hB0 : BB 0=B := by
    dsimp only [BB,W,E,B]
    rw [rot_zero,hU]
    funext k
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
  have hw0 : w 0=raw v := by
    dsimp only [w]; rw [hB0]; exact d.repr.symm
  have hV0 : V 0=v.val := by
    funext i; ext k
    change w 0 i k=v.val i k
    rw [hw0] <;> rfl
  have hBB : Continuous BB := continuous_const.add (continuous_rot U b)
  have wcont (i : Fin 5) : Continuous (fun s => w s i) := by
    fin_cases i
    · change Continuous (fun _ : ℝ => -(2:ℝ) • W); exact continuous_const
    · change Continuous (fun s : ℝ => W-BB s+D); exact (continuous_const.sub hBB).add continuous_const
    · change Continuous (fun s : ℝ => W-BB s-D); exact (continuous_const.sub hBB).sub continuous_const
    · change Continuous (fun s : ℝ => BB s+E); exact hBB.add continuous_const
    · change Continuous (fun s : ℝ => BB s-E); exact hBB.sub continuous_const
  have single (s : ℝ) (i : Fin 5) : ‖V s i‖^2=C53GraphGeometry.sq (w s i) := norm_sq_raw _
  have pair (s : ℝ) (i j : Fin 5) : ‖V s i+V s j‖^2=C53GraphGeometry.sq (w s i+w s j) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [V,C53GraphGeometry.sq,dot,pow_two]
  have htotal (s : ℝ) : total (V s)=0 := by
    have hz : (∑ i,w s i)=0 := by
      rw [sum5]; funext k
      change -(2:ℝ)*W k+((W k-BB s k+D k)+((W k-BB s k-D k)+((BB s k+E k)+(BB s k-E k))))=0
      ring
    ext k
    have hh := congrFun hz k
    change (∑ i : Fin 5,V s i) k=0
    simpa [V,sum5,Pi.add_apply,Pi.zero_apply] using hh
  have fixed0 (s : ℝ) : V s 0=v.val 0 := by rw [← hV0] <;> rfl
  have active (s : ℝ) := tail_sphere W D E U b hu hb hub s
  have single_strict (i : Fin 5) (h : ‖v.val i‖<1) : ∀ᶠ s in 𝓝 (0:ℝ), ‖V s i‖≤1 := by
    have h0 : C53GraphGeometry.sq (w 0 i)<1 := by rw [← single,hV0]; exact sq_strict _ h
    have hh := strict_constraint_persists _ (continuous_sq _ (wcont i)).continuousAt h0
    filter_upwards [hh] with s hs
    exact norm_bound _ (by rw [single]; exact hs.le)
  have pair_strict (i j : Fin 5) (h : actualGraph v i j=true) : ∀ᶠ s in 𝓝 (0:ℝ), ‖V s i+V s j‖≤1 := by
    have hs := slack_positive v hm.1 i j h
    have h0 : C53GraphGeometry.sq (w 0 i+w 0 j)<1 := by
      rw [← pair,hV0]
      unfold C53Slack.delta at hs
      linarith only [hs]
    have hh := strict_constraint_persists _ (continuous_sq _ ((wcont i).add (wcont j))).continuousAt h0
    filter_upwards [hh] with s hs
    exact norm_bound _ (by rw [pair]; exact hs.le)
  have pair_fixed (i j : Fin 5) (hij : i≠j) (h : ∀ s, w s i+w s j=w 0 i+w 0 j) :
      ∀ᶠ s in 𝓝 (0:ℝ), ‖V s i+V s j‖≤1 := by
    exact Filter.Eventually.of_forall (fun s => norm_bound _ (by rw [pair,h s,← pair,hV0]; exact sq_bound _ (hm.1.2.2 i j hij)))
  have p04 : ∀ᶠ s in 𝓝 (0:ℝ), ‖V s 0+V s 4‖≤1 := by
    apply Filter.Eventually.of_forall
    intro s
    apply norm_bound
    rw [pair]
    exact (active s).1.le
  have p01 := pair_strict 0 1 (by rw [hg]; decide)
  have p02 := pair_strict 0 2 (by rw [hg]; decide)
  have p03 := pair_strict 0 3 (by rw [hg]; decide)
  have p12 := pair_strict 1 2 (by rw [hg]; decide)
  have p34 := pair_strict 3 4 (by rw [hg]; decide)
  have p13 := pair_fixed 1 3 (by decide) (fun s => (active s).2.1.trans (active 0).2.1.symm)
  have p14 := pair_fixed 1 4 (by decide) (fun s => (active s).2.2.1.trans (active 0).2.2.1.symm)
  have p23 := pair_fixed 2 3 (by decide) (fun s => (active s).2.2.2.1.trans (active 0).2.2.2.1.symm)
  have p24 := pair_fixed 2 4 (by decide) (fun s => (active s).2.2.2.2.trans (active 0).2.2.2.2.symm)
  have singles : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, ‖V s i‖≤1 := by
    apply Filter.eventually_all.2
    intro i
    fin_cases i
    · change ∀ᶠ s in 𝓝 (0:ℝ), ‖V s (0 : Fin 5)‖≤1
      exact Filter.Eventually.of_forall (fun s => by rw [fixed0 s]; exact hm.1.2.1 0)
    · exact single_strict 1 d.strict1
    · exact single_strict 2 d.strict2
    · exact single_strict 3 d.strict3
    · exact single_strict 4 d.strict4
  have pairs : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i j, i≠j → ‖V s i+V s j‖≤1 := by
    filter_upwards [p01,p02,p03,p04,p12,p13,p14,p23,p24,p34] with s h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    exact all_distinct_pairs (fun i j => ‖V s i+V s j‖≤1)
      (fun i j h => by rwa [add_comm (V s j) (V s i)])
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  have feasible : ∀ᶠ s in 𝓝 (0:ℝ), V s∈zeroBody := by
    filter_upwards [singles,pairs] with s hs hp
    exact ⟨htotal s,hs,hp⟩
  let X : Fin 4 → V3 := ![-(raw v 1),-(raw v 2),raw v 3,raw v 4]
  let p : Fin 4 → ℝ := ![‖v.val 1‖,‖v.val 2‖,‖v.val 3‖,‖v.val 4‖]
  let n : Fin 4 → ℝ → ℝ := fun i => C53Lemma13Circle.moving U b (U-X i)
  have hshift (s : ℝ) : BB s-B=rot U b s-U := by
    dsimp only [BB,W,E,B]; rw [hU]
    funext k; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
  have hvec (s : ℝ) :
      rot U b s-(U-X 0)= -w s 1 ∧ rot U b s-(U-X 1)= -w s 2 ∧
      rot U b s-(U-X 2)=w s 3 ∧ rot U b s-(U-X 3)=w s 4 := by
    have h := hshift s
    have hrep := d.repr
    change raw v=triangleTuple W D E B at hrep
    have h1 : raw v 1=W-B+D := by rw [hrep]; rfl
    have h2 : raw v 2=W-B-D := by rw [hrep]; rfl
    have h3 : raw v 3=B+E := by rw [hrep]; rfl
    have h4 : raw v 4=B-E := by rw [hrep]; rfl
    constructor
    · change rot U b s-(U- -raw v 1)= -(W-BB s+D)
      rw [h1]
      calc
        _ = (rot U b s-U)-(W-B+D) := by abel
        _ = _ := by rw [← h]; abel
    · refine ⟨?_,?_,?_⟩
      · change rot U b s-(U- -raw v 2)= -(W-BB s-D)
        rw [h2]
        calc
          _ = (rot U b s-U)-(W-B-D) := by abel
          _ = _ := by rw [← h]; abel
      · change rot U b s-(U-raw v 3)=BB s+E
        rw [h3]
        calc
          _ = (rot U b s-U)+(B+E) := by abel
          _ = _ := by rw [← h]; abel
      · change rot U b s-(U-raw v 4)=BB s-E
        rw [h4]
        calc
          _ = (rot U b s-U)+(B-E) := by abel
          _ = _ := by rw [← h]; abel
  have hn_eq (s : ℝ) : n 0 s=‖V s 1‖ ∧ n 1 s=‖V s 2‖ ∧ n 2 s=‖V s 3‖ ∧ n 3 s=‖V s 4‖ := by
    obtain ⟨e1,e2,e3,e4⟩ := hvec s
    refine ⟨?_,?_,?_,?_⟩
    · change Real.sqrt (C53GraphGeometry.sq (rot U b s-(U-X 0)))=‖V s 1‖
      rw [e1,sq_neg_raw,← single,Real.sqrt_sq (norm_nonneg _)]
    · change Real.sqrt (C53GraphGeometry.sq (rot U b s-(U-X 1)))=‖V s 2‖
      rw [e2,sq_neg_raw,← single,Real.sqrt_sq (norm_nonneg _)]
    · change Real.sqrt (C53GraphGeometry.sq (rot U b s-(U-X 2)))=‖V s 3‖
      rw [e3,← single,Real.sqrt_sq (norm_nonneg _)]
    · change Real.sqrt (C53GraphGeometry.sq (rot U b s-(U-X 3)))=‖V s 4‖
      rw [e4,← single,Real.sqrt_sq (norm_nonneg _)]
  have hn0 (i : Fin 4) : n i 0=p i := by
    obtain ⟨e1,e2,e3,e4⟩ := hn_eq 0
    rw [hV0] at e1 e2 e3 e4
    fin_cases i
    · exact e1
    · exact e2
    · exact e3
    · exact e4
  have hp (i : Fin 4) : 0<p i := by
    have h := C53FeasibleFamily.positive_at_maximum v.val hm
    fin_cases i
    · exact h 1
    · exact h 2
    · exact h 3
    · exact h 4
  let a := fun i : Fin 4 => 1-dot (X i) U
  let j := fun i : Fin 4 => -dot (X i) b
  have he (i : Fin 4) (s : ℝ) : (n i s)^2=(p i)^2+4*s*(s*a i-j i)/(1+s^2) := by
    have h := C53Lemma13Circle.moving_sq U b (U-X i) (hb.trans hu.symm) hub s
    change (n i s)^2=(n i 0)^2+4*s*(s*dot U (U-X i)-dot b (U-X i))/(1+s^2) at h
    have h1 : dot U (U-X i)=a i := by
      dsimp only [a]
      rw [dot_symm (X i) U,← hu]
      simp only [dot3,sq3,Pi.sub_apply]; ring
    have h2 : dot b (U-X i)=j i := by
      dsimp only [j]
      have hbu : dot b U=0 := by rw [dot_symm,hub]
      rw [dot_symm (X i) b]
      simp only [dot3,Pi.sub_apply] at hbu ⊢
      linear_combination hbu
    rw [hn0 i,h1,h2] at h
    exact h
  have hmax : ∀ᶠ s in 𝓝 (0:ℝ), (∑ i,n i s)≤∑ i,p i := by
    filter_upwards [feasible] with s hs
    have h := hm.2 (V s) hs
    obtain ⟨e1,e2,e3,e4⟩ := hn_eq s
    unfold lengthSum at h
    simp only [sum5,fixed0] at h
    simp only [sum4,e1,e2,e3,e4]
    change ‖V s 1‖+(‖V s 2‖+(‖V s 3‖+‖V s 4‖))≤‖v.val 1‖+(‖v.val 2‖+(‖v.val 3‖+‖v.val 4‖))
    linarith only [h]
  have hh : (∑ i : Fin 4, (a i/p i-(j i)^2/(p i)^3))≤0 :=
    four_curvature n p a j hp hn0 (fun i s => Real.sqrt_nonneg _)
      (fun i => (C53Lemma13Circle.moving_continuous U b (U-X i)).continuousAt) he hmax
  dsimp only [a,j] at hh
  simpa only [neg_sq] using hh

/-- The two angular second derivatives sum to a strictly positive trace,
contradicting the two local maximum inequalities. -/
theorem exclude_tail (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=tail) : False := by
  obtain ⟨d⟩ := actual_data v hm hg
  let U := d.B-d.E-(2:ℝ) • d.W
  have hU : U=raw v 0+raw v 4 := by
    rw [d.repr]
    change d.B-d.E-(2:ℝ) • d.W= -(2:ℝ) • d.W+(d.B-d.E)
    funext k
    simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hu : C53GraphGeometry.sq U=1 := by
    rw [hU,pairraw]
    have h := slack_zero v 0 4 (by decide) (by rw [hg]; decide)
    unfold C53Slack.delta at h
    linarith only [h]
  obtain ⟨b,c,hb,hc,hub,huc,hbasis⟩ := tangent_basis U hu
  let X : Fin 4 → V3 := ![-(raw v 1),-(raw v 2),raw v 3,raw v 4]
  let p : Fin 4 → ℝ := ![‖v.val 1‖,‖v.val 2‖,‖v.val 3‖,‖v.val 4‖]
  have hp (i : Fin 4) : 0<p i := by
    have h := C53FeasibleFamily.positive_at_maximum v.val hm
    fin_cases i
    · exact h 1
    · exact h 2
    · exact h 3
    · exact h 4
  have hx (i : Fin 4) : C53GraphGeometry.sq (X i)=(p i)^2 := by
    fin_cases i
    · change C53GraphGeometry.sq (-raw v 1)=‖v.val 1‖^2; rw [sq_neg_raw,normraw]
    · change C53GraphGeometry.sq (-raw v 2)=‖v.val 2‖^2; rw [sq_neg_raw,normraw]
    · exact normraw v 3
    · exact normraw v 4
  have cb : (∑ i : Fin 4, ((1-dot (X i) U)/p i-(dot (X i) b)^2/(p i)^3))≤0 :=
    actual_tangent_curvature v hm hg d U b rfl hu hb hub
  have cc : (∑ i : Fin 4, ((1-dot (X i) U)/p i-(dot (X i) c)^2/(p i)^3))≤0 :=
    actual_tangent_curvature v hm hg d U c rfl hu hc huc
  let w := d.η 0+d.η 4-d.τ*d.l 0*d.l 4
  have hstat := radial_stationarity v hg d U
  rw [← hU] at hstat
  change -dot (raw v 1) U/‖v.val 1‖-dot (raw v 2) U/‖v.val 2‖+dot (raw v 3) U/‖v.val 3‖+dot (raw v 4) U/‖v.val 4‖=w*dot U U at hstat
  have hUU : dot U U=1 := hu
  rw [hUU,mul_one] at hstat
  have hsum : (∑ i : Fin 4, (dot (X i) U/p i))=w := by
    have hneg (Y : V3) : dot (-Y) U= -dot Y U := by simp only [dot3,Pi.neg_apply]; ring
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change dot (-raw v 1) U/‖v.val 1‖+(dot (-raw v 2) U/‖v.val 2‖+(dot (raw v 3) U/‖v.val 3‖+dot (raw v 4) U/‖v.val 4‖))=w
    rw [hneg (raw v 1),hneg (raw v 2)]
    simpa only [sub_eq_add_neg, neg_div, add_assoc] using hstat
  have trace0 : 0<(∑ i : Fin 4, (1/p i))-2*w := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change 0<1/‖v.val 1‖+(1/‖v.val 2‖+(1/‖v.val 3‖+1/‖v.val 4‖))-2*w
    have h := d.trace_pos
    change 0<1/‖v.val 1‖+1/‖v.val 2‖+1/‖v.val 3‖+1/‖v.val 4‖-2*w at h
    linarith only [h]
  have term (i : Fin 4) :
      ((1-dot (X i) U)/p i-(dot (X i) b)^2/(p i)^3)+
      ((1-dot (X i) U)/p i-(dot (X i) c)^2/(p i)^3)=
      1/p i-2*(dot (X i) U/p i)+(dot (X i) U)^2/(p i)^3 := by
    have h := hbasis (X i)
    rw [hx i,dot_symm b (X i),dot_symm c (X i),dot_symm U (X i)] at h
    calc
      _ = 2*(1-dot (X i) U)/p i-((dot (X i) b)^2+(dot (X i) c)^2)/(p i)^3 := by ring
      _ = 2*(1-dot (X i) U)/p i-((p i)^2-(dot (X i) U)^2)/(p i)^3 := by rw [h]
      _ = _ := by field_simp [(hp i).ne'] <;> ring
  have htrace :
      (∑ i : Fin 4, ((1-dot (X i) U)/p i-(dot (X i) b)^2/(p i)^3))+
      (∑ i : Fin 4, ((1-dot (X i) U)/p i-(dot (X i) c)^2/(p i)^3))=
      (∑ i : Fin 4, (1/p i))-2*w+(∑ i : Fin 4, ((dot (X i) U)^2/(p i)^3)) := by
    have ht : (∑ i : Fin 4, (((1-dot (X i) U)/p i-(dot (X i) b)^2/(p i)^3)+
        ((1-dot (X i) U)/p i-(dot (X i) c)^2/(p i)^3)))=
        ∑ i : Fin 4, (1/p i-2*(dot (X i) U/p i)+(dot (X i) U)^2/(p i)^3) := Finset.sum_congr rfl (fun i _ => term i)
    calc
      _ = (∑ i : Fin 4, (((1-dot (X i) U)/p i-(dot (X i) b)^2/(p i)^3)+
          ((1-dot (X i) U)/p i-(dot (X i) c)^2/(p i)^3))) := by rw [Finset.sum_add_distrib]
      _ = (∑ i : Fin 4, (1/p i-2*(dot (X i) U/p i)+(dot (X i) U)^2/(p i)^3)) := ht
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hsum]
  have hnon : 0≤∑ i : Fin 4, ((dot (X i) U)^2/(p i)^3) := by
    exact Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (pow_nonneg (hp i).le _))
  linarith only [cb,cc,htrace,trace0,hnon]

#print axioms tangent_basis
#print axioms radial_stationarity
#print axioms four_curvature
#print axioms actual_tangent_curvature
#print axioms exclude_tail
end C53Lemma16End
