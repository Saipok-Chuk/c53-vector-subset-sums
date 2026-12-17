import C53Lemma17Stress
import C53Lemma13Circle
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! Lemma 17 (bull.tex), feasible circle and exclusion of the unit center.
Uses the certified rational-circle expansion from Lemma 13. -/
open scoped BigOperators Topology
open Filter Set
noncomputable section
namespace C53Lemma17Circle
open C53Reduction C53Existence C53KKT C53GraphLift
open C53GraphGeometry C53GraphArcs C53ActualGraphFrames C53Lemma17Stress
open C53Lemma13Circle (J quarter_turn moving moving_continuous moving_sq local_circle_curvature angular_curvature)
abbrev Z := ZeroSum E3
set_option maxHeartbeats 12000000

private theorem sum5 {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    (∑ i, f i) = f 0+(f 1+(f 2+(f 3+f 4))) := by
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

/-- The paper's bull labels, in the same circle as Lemma 13. -/
def bullTuple (A B c y : V3) : Fin 5 → V3 :=
  ![y-B,-y-A,c,A-(1/2:ℝ) • c,B-(1/2:ℝ) • c]

private theorem bull_zero (A B c y : V3) : (∑ i, bullTuple A B c y i)=0 := by
  funext k
  simp [bullTuple,sum5,Pi.smul_apply,smul_eq_mul]
  <;> ring

theorem actual_circle (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=bull) (o : BullData v) :
    ∃ A B c y j : V3,
      raw v=bullTuple A B c y ∧
      dot y c=0 ∧ C53GraphGeometry.sq y=1-C53GraphGeometry.sq c/4 ∧
      j=J c y ‖v.val 2‖ ∧ C53GraphGeometry.sq j=C53GraphGeometry.sq y ∧ dot y j=0 ∧ dot j c=0 ∧
      dot c A=(1-‖v.val 3‖^2)/2 ∧ dot c B=(1-‖v.val 4‖^2)/2 ∧
      C53GraphGeometry.sq A=1-‖v.val 2‖^2/4-(1-‖v.val 3‖^2)/2 ∧
      C53GraphGeometry.sq B=1-‖v.val 2‖^2/4-(1-‖v.val 4‖^2)/2 ∧
      (dot y B/‖v.val 0‖-(dot j B)^2/‖v.val 0‖^3)+
        (-dot y A/‖v.val 1‖-(dot j A)^2/‖v.val 1‖^3)≤0 := by
  obtain ⟨A,B,c,y,hframe,hy,hR,hcA,hcB,hA,hB⟩ := bull_frame v hg
  have href : raw v=bullTuple A B c y := by
    funext i
    fin_cases i
    · exact congrFun hframe (1:Fin 5)
    · exact congrFun hframe (3:Fin 5)
    · exact congrFun hframe (2:Fin 5)
    · exact congrFun hframe (0:Fin 5)
    · exact congrFun hframe (4:Fin 5)
  have hp := C53FeasibleFamily.positive_at_maximum v.val hm
  have hc : c=raw v 2 := by
    have hh := congrFun href (2:Fin 5)
    simpa [bullTuple] using hh.symm
  have hc2 : C53GraphGeometry.sq c=‖v.val 2‖^2 := by rw [hc,normraw]
  let j := J c y ‖v.val 2‖
  obtain ⟨hj,hyj,hjc,_⟩ := quarter_turn c y B ‖v.val 2‖ (hp 2) hc2 hy
  change C53GraphGeometry.sq j=C53GraphGeometry.sq y at hj
  change dot y j=0 at hyj
  change dot j c=0 at hjc
  let w := fun s : ℝ => bullTuple A B c (rot y j s)
  let W : ℝ → Tuple E3 := fun s i => WithLp.toLp 2 (w s i)
  have hw0 : w 0=raw v := by
    dsimp [w]
    rw [rot_zero,← href]
  have hW0 : W 0=v.val := by
    funext i
    ext k
    change w 0 i k=v.val i k
    rw [hw0] <;> rfl
  have wcont (i : Fin 5) : Continuous (fun s => w s i) := by
    have hr := continuous_rot y j
    fin_cases i
    all_goals simp [w,bullTuple] <;> fun_prop
  have single (s : ℝ) (i : Fin 5) : ‖W s i‖^2=C53GraphGeometry.sq (w s i) := norm_sq_raw _
  have pair (s : ℝ) (i k : Fin 5) : ‖W s i+W s k‖^2=C53GraphGeometry.sq (w s i+w s k) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [W,C53GraphGeometry.sq,dot,pow_two]
  have htotal (s : ℝ) : total (W s)=0 := by
    ext k
    have hz := congrFun (bull_zero A B c (rot y j s)) k
    change (∑ i : Fin 5,W s i) k=0
    simpa [W,w,sum5,Pi.add_apply,Pi.zero_apply] using hz
  have fixed3 (s : ℝ) : W s 3=v.val 3 := by rw [← hW0] <;> rfl
  have fixed2 (s : ℝ) : W s 2=v.val 2 := by rw [← hW0] <;> rfl
  have fixed4 (s : ℝ) : W s 4=v.val 4 := by rw [← hW0] <;> rfl
  have active_preserved (s : ℝ) (i k : Fin 5) (hik : i≠k) (h : bull i k=false) :
      C53GraphGeometry.sq (w s i+w s k)=C53GraphGeometry.sq (w 0 i+w 0 k) := by
    obtain ⟨hplus,hminus⟩ := circle_pair_preservation y j c hj.symm hyj hy hjc (by linarith only [hR]) s
    obtain ⟨hplus0,hminus0⟩ := circle_pair_preservation y j c hj.symm hyj hy hjc (by linarith only [hR]) 0
    have e04 (t : ℝ) : w t 0+w t 4=rot y j t-(1/2:ℝ) • c := by
      funext k
      simp [w,bullTuple,Pi.smul_apply,smul_eq_mul] <;> ring
    have e13 (t : ℝ) : w t 1+w t 3= -(rot y j t+(1/2:ℝ) • c) := by
      funext k
      simp [w,bullTuple,Pi.smul_apply,smul_eq_mul] <;> ring
    have hneg (x : V3) : C53GraphGeometry.sq (-x)=C53GraphGeometry.sq x := by
      simp only [sq3,Pi.neg_apply,neg_mul_neg]
    have e04' : C53GraphGeometry.sq (w s 0+w s 4)=C53GraphGeometry.sq (w 0 0+w 0 4) := by
      rw [e04 s,e04 0,hminus,hminus0]
    have e13' : C53GraphGeometry.sq (w s 1+w s 3)=C53GraphGeometry.sq (w 0 1+w 0 3) := by
      rw [e13 s,e13 0,hneg (rot y j s+(1/2:ℝ) • c),hneg (rot y j 0+(1/2:ℝ) • c),hplus,hplus0]
    fin_cases i <;> fin_cases k
    · exact (hik rfl).elim
    · exfalso; revert h; decide
    · exfalso; revert h; decide
    · exfalso; revert h; decide
    · exact e04'
    · exfalso; revert h; decide
    · exact (hik rfl).elim
    · exfalso; revert h; decide
    · exact e13'
    · exfalso; revert h; decide
    · exfalso; revert h; decide
    · exfalso; revert h; decide
    · exact (hik rfl).elim
    · rfl
    · rfl
    · exfalso; revert h; decide
    · change C53GraphGeometry.sq (w s 3+w s 1)=C53GraphGeometry.sq (w 0 3+w 0 1); rw [add_comm (w s 3) (w s 1),add_comm (w 0 3) (w 0 1)]; exact e13'
    · rfl
    · exact (hik rfl).elim
    · rfl
    · change C53GraphGeometry.sq (w s 4+w s 0)=C53GraphGeometry.sq (w 0 4+w 0 0); rw [add_comm (w s 4) (w s 0),add_comm (w 0 4) (w 0 0)]; exact e04'
    · exfalso; revert h; decide
    · rfl
    · rfl
    · exact (hik rfl).elim
  have single_near (i : Fin 5) : ∀ᶠ s in 𝓝 (0:ℝ), ‖W s i‖≤1 := by
    have strict_near (k : Fin 5) (hstrict : ‖v.val k‖<1) : ∀ᶠ s in 𝓝 (0:ℝ), ‖W s k‖≤1 := by
      have hb : C53GraphGeometry.sq (w 0 k)<1 := by rw [← single,hW0]; exact sq_strict _ hstrict
      have hh := strict_constraint_persists _ (continuous_sq _ (wcont k)).continuousAt hb
      filter_upwards [hh] with s hs
      exact norm_bound _ (by rw [single]; exact hs.le)
    fin_cases i
    · exact strict_near 0 o.strict0
    · exact strict_near 1 o.strict1
    · change ∀ᶠ s in 𝓝 (0:ℝ), ‖W s (2 : Fin 5)‖≤1
      exact Filter.Eventually.of_forall (fun s => by
        rw [fixed2 s]
        exact hm.1.2.1 2)
    · change ∀ᶠ s in 𝓝 (0:ℝ), ‖W s (3 : Fin 5)‖≤1
      exact Filter.Eventually.of_forall (fun s => by
        rw [fixed3 s]
        exact hm.1.2.1 3)
    · change ∀ᶠ s in 𝓝 (0:ℝ), ‖W s (4 : Fin 5)‖≤1
      exact Filter.Eventually.of_forall (fun s => by
        rw [fixed4 s]
        exact hm.1.2.1 4)
  have pair_near (i k : Fin 5) : ∀ᶠ s in 𝓝 (0:ℝ), i≠k → ‖W s i+W s k‖≤1 := by
    by_cases hik : i=k
    · exact Filter.Eventually.of_forall (fun _ h => (h hik).elim)
    · by_cases h : bull i k=false
      · exact Filter.Eventually.of_forall (fun s _ => norm_bound _ (by
          rw [pair,active_preserved s i k hik h,← pair,hW0]
          exact sq_bound _ (hm.1.2.2 i k hik)))
      · have ht : actualGraph v i k=true := by
          rw [hg]
          have bool_true (b : Bool) (hb : b ≠ false) : b = true := by
            cases b with
            | false => exact (hb rfl).elim
            | true => rfl
          exact bool_true (bull i k) h
        have hs := C53ExactGraphInputs.slack_positive v hm.1 i k ht
        have hb : C53GraphGeometry.sq (w 0 i+w 0 k)<1 := by
          rw [← pair,hW0]
          unfold C53Slack.delta at hs
          linarith only [hs]
        have hcont := continuous_sq _ ((wcont i).add (wcont k))
        have hh := strict_constraint_persists _ hcont.continuousAt hb
        filter_upwards [hh] with s hs
        intro _
        exact norm_bound _ (by rw [pair]; exact hs.le)
  have hall1 : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, ‖W s i‖≤1 := Filter.eventually_all.2 single_near
  have hall2 : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i k, i≠k → ‖W s i+W s k‖≤1 := by
    apply Filter.eventually_all.2
    intro i
    exact Filter.eventually_all.2 (pair_near i)
  have hfeas : ∀ᶠ s in 𝓝 (0:ℝ), W s∈zeroBody := by
    filter_upwards [hall1,hall2] with s h1 h2
    exact ⟨htotal s,h1,h2⟩
  have moving1 (s : ℝ) : moving y j B s=‖W s 0‖ := by
    unfold moving
    have he := single s 0
    change ‖W s 0‖^2=C53GraphGeometry.sq (rot y j s-B) at he
    rw [← he,Real.sqrt_sq (norm_nonneg _)]
  have moving3 (s : ℝ) : moving y j (-A) s=‖W s 1‖ := by
    unfold moving
    have he := single s 1
    change ‖W s 1‖^2=C53GraphGeometry.sq (-rot y j s-A) at he
    have he' : C53GraphGeometry.sq (rot y j s-(-A))=C53GraphGeometry.sq (-rot y j s-A) := by
      simp only [sq3,Pi.sub_apply,Pi.neg_apply]
      ring
    rw [he',← he,Real.sqrt_sq (norm_nonneg _)]
  let p := ‖v.val 0‖
  let q := ‖v.val 1‖
  have hn : moving y j B 0=p := by rw [moving1,hW0]
  have hq : moving y j (-A) 0=q := by rw [moving3,hW0]
  have hmax : ∀ᶠ s in 𝓝 (0:ℝ), moving y j B s+moving y j (-A) s≤p+q := by
    filter_upwards [hfeas] with s hs
    have hh := hm.2 (W s) hs
    simp only [lengthSum,sum5,fixed3,fixed2,fixed4] at hh
    rw [moving1,moving3]
    dsimp [p,q]
    linarith only [hh]
  have hdotneg (x : V3) : dot x (-A)= -dot x A := by
    simp only [dot3,Pi.neg_apply]
    ring
  have hcurv := local_circle_curvature (moving y j B) (moving y j (-A)) p q (dot y B) (dot y (-A)) (dot j B) (dot j (-A))
      (hp 0) (hp 1) hn hq (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
      (moving_continuous y j B).continuousAt (moving_continuous y j (-A)).continuousAt
      (fun s => by rw [moving_sq y j B hj hyj,hn]) (fun s => by rw [moving_sq y j (-A) hj hyj,hq]) hmax
  simp only [hdotneg,neg_sq] at hcurv
  rw [normraw] at hcA hcB hA hB
  rw [hc2] at hA hB
  exact ⟨A,B,c,y,j,href,hy,hR,rfl,hj,hyj,hjc,hcA,hcB,hA,hB,hcurv⟩

theorem strict_center (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=bull) : ‖v.val 2‖<1 := by
  obtain ⟨o⟩ := actual_data v hm hg
  obtain ⟨A,B,c,y,j,href,hy,hR,hj,_,_,_,hcA,hcB,hA,hB,hcurv⟩ := actual_circle v hm hg o
  have hpall := C53FeasibleFamily.positive_at_maximum v.val hm
  let h := ‖v.val 2‖
  let p := ‖v.val 0‖
  let q := ‖v.val 1‖
  let r := ‖v.val 3‖
  let s := ‖v.val 4‖
  have hh : 0<h := hpall 2
  have hp : 0<p := hpall 0
  have hq : 0<q := hpall 1
  have hr : 0<r := hpall 3
  have hs : 0<s := hpall 4
  have hc : c=raw v 2 := by simpa [bullTuple] using (congrFun href (2:Fin 5)).symm
  have hc2 : C53GraphGeometry.sq c=h^2 := by rw [hc,normraw]
  have hR' : C53GraphGeometry.sq y=1-h^2/4 := by rw [hc2] at hR; exact hR
  have hlen1 : p^2=C53GraphGeometry.sq y+C53GraphGeometry.sq B-2*dot y B := by
    have he := normraw v 0
    rw [href] at he
    change C53GraphGeometry.sq (y-B)=p^2 at he
    simp only [sq3,dot3,Pi.sub_apply] at he ⊢
    nlinarith only [he]
  have hlen3 : q^2=C53GraphGeometry.sq y+C53GraphGeometry.sq A-2*(-dot y A) := by
    have he := normraw v 1
    rw [href] at he
    change C53GraphGeometry.sq (-y-A)=q^2 at he
    simp only [sq3,dot3,Pi.sub_apply,Pi.neg_apply] at he ⊢
    nlinarith only [he]
  have hJB := (quarter_turn c y B h hh hc2 hy).2.2.2
  have hJA := (quarter_turn c y A h hh hc2 hy).2.2.2
  change j=J c y h at hj
  rw [← hj] at hJB hJA
  change dot c A=(1-r^2)/2 at hcA
  change dot c B=(1-s^2)/2 at hcB
  change C53GraphGeometry.sq A=1-h^2/4-(1-r^2)/2 at hA
  change C53GraphGeometry.sq B=1-h^2/4-(1-s^2)/2 at hB
  have hJB' : (dot j B)^2=C53GraphGeometry.sq y*(C53GraphGeometry.sq B-(1-s^2)^2/(4*h^2))-(dot y B)^2 := by
    rw [hJB,hcB]
    field_simp [hh.ne'] <;> ring
  have hJA' : (dot j A)^2=C53GraphGeometry.sq y*(C53GraphGeometry.sq A-(1-r^2)^2/(4*h^2))-(-dot y A)^2 := by
    rw [hJA,hcA]
    field_simp [hh.ne'] <;> ring
  have cp := angular_curvature p (h^2) (C53GraphGeometry.sq y) (C53GraphGeometry.sq B) (dot y B) (dot j B) (1-s^2)
    hp (pow_pos hh 2) hR' (by linarith only [hB,hR']) hlen1 hJB'
  have cq := angular_curvature q (h^2) (C53GraphGeometry.sq y) (C53GraphGeometry.sq A) (-dot y A) (dot j A) (1-r^2)
    hq (pow_pos hh 2) hR' (by linarith only [hA,hR']) hlen3 hJA'
  change (dot y B/p-(dot j B)^2/p^3)+(-dot y A/q-(dot j A)^2/q^3)≤0 at hcurv
  by_contra! hnot
  have hone : h=1 := le_antisymm (hm.1.2.1 2) hnot
  have h02 := C53ExactGraphInputs.slack_positive v hm.1 0 2 (by rw [hg]; decide)
  have h12 := C53ExactGraphInputs.slack_positive v hm.1 1 2 (by rw [hg]; decide)
  unfold C53Slack.delta at h02 h12
  have hpair02 := pairraw v 0 2
  have hpair12 := pairraw v 1 2
  rw [href] at hpair02 hpair12
  change C53GraphGeometry.sq ((y-B)+c)=‖v.val 0+v.val 2‖^2 at hpair02
  change C53GraphGeometry.sq ((-y-A)+c)=‖v.val 1+v.val 2‖^2 at hpair12
  have hv0 := normraw v 0
  have hv1 := normraw v 1
  rw [href] at hv0 hv1
  change C53GraphGeometry.sq (y-B)=p^2 at hv0
  change C53GraphGeometry.sq (-y-A)=q^2 at hv1
  have hh02 : ‖v.val 0+v.val 2‖^2=p^2+h^2-(1-s^2) := by
    simp only [sq3,dot3,Pi.add_apply,Pi.sub_apply,Pi.neg_apply] at hpair02 hv0 hc2 hcB hy
    nlinarith only [hpair02,hv0,hc2,hcB,hy]
  have hh12 : ‖v.val 1+v.val 2‖^2=q^2+h^2-(1-r^2) := by
    simp only [sq3,dot3,Pi.add_apply,Pi.sub_apply,Pi.neg_apply] at hpair12 hv1 hc2 hcA hy
    nlinarith only [hpair12,hv1,hc2,hcA,hy]
  rw [hh02,hone] at h02
  rw [hh12,hone] at h12
  have hp2 : p^2<1-s^2 := by nlinarith only [h02]
  have hq2 : q^2<1-r^2 := by nlinarith only [h12]
  have hp4 : p^4<(1-s^2)^2 := by
    have hp0 : 0≤p^2 := by positivity
    have he := mul_pos (sub_pos.mpr hp2) (show 0<1-s^2+p^2 by linarith only [hp0,hp2])
    nlinarith only [he]
  have hq4 : q^4<(1-r^2)^2 := by
    have hq0 : 0≤q^2 := by positivity
    have he := mul_pos (sub_pos.mpr hq2) (show 0<1-r^2+q^2 by linarith only [hq0,hq2])
    nlinarith only [he]
  rw [hone] at cp cq
  norm_num at cp cq
  have pp : 0<dot y B/p-(dot j B)^2/p^3 := by
    by_contra! hbad
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0≤4*p^3 by positivity) hbad
    nlinarith only [hh,cp,hp4]
  have qq : 0< -dot y A/q-(dot j A)^2/q^3 := by
    by_contra! hbad
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0≤4*q^3 by positivity) hbad
    nlinarith only [hh,cq,hq4]
  linarith only [pp,qq,hcurv]

/-- After the unit-center contradiction, the two remaining fixed
singletons are strict. The same normalized stress also gives h > r,s. -/
theorem strict_layers (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=bull) (o : BullData v) :
    (∀ i : Fin 5, ‖v.val i‖<1) ∧ (∀ i : Fin 5, o.σ i=0) ∧
      ‖v.val 3‖<‖v.val 2‖ ∧ ‖v.val 4‖<‖v.val 2‖ := by
  let f := C53TriangleStress.f o.y o.H
  have hdiff3 : f 3-f 2=(o.y 2-o.y 3)*(1-o.y 3+o.y 4-o.y 2) := by
    dsimp only [f]
    rw [o.terms3,o.terms2]
    ring
  have hdiff4 : f 4-f 2=(o.y 4-o.y 2)*(o.y 4+o.y 2-o.y 3) := by
    dsimp only [f]
    rw [o.terms4,o.terms2]
    ring
  have h3 : 0<f 3-f 2 := by
    rw [hdiff3]
    exact mul_pos (sub_pos.mpr o.order32) (by linarith only [o.order32,o.order24,o.lt4])
  have h4 : 0<f 4-f 2 := by
    rw [hdiff4]
    exact mul_pos (sub_pos.mpr o.order24) (by linarith only [o.pos3,o.order32,o.order24])
  have hp := C53FeasibleFamily.positive_at_maximum v.val hm
  have hs2 := strict_center v hm hg
  have hz2 := o.sigma_strict 2 hs2
  have hr2 := o.reciprocal 2
  have hr3 := o.reciprocal 3
  have hr4 := o.reciprocal 4
  change 1/‖v.val 2‖=o.σ 2+o.θ*f 2 at hr2
  change 1/‖v.val 3‖=o.σ 3+o.θ*f 3 at hr3
  change 1/‖v.val 4‖=o.σ 4+o.θ*f 4 at hr4
  have hcmp3 : 1/‖v.val 2‖<1/‖v.val 3‖ := by
    have hmul := mul_pos o.theta_pos h3
    nlinarith only [hmul,hr2,hr3,hz2,o.sigma_nonneg 3]
  have hcmp4 : 1/‖v.val 2‖<1/‖v.val 4‖ := by
    have hmul := mul_pos o.theta_pos h4
    nlinarith only [hmul,hr2,hr4,hz2,o.sigma_nonneg 4]
  have hl3 : ‖v.val 3‖<‖v.val 2‖ := by
    have he := (div_lt_div_iff₀ (hp 2) (hp 3)).1 hcmp3
    simpa only [one_mul] using he
  have hl4 : ‖v.val 4‖<‖v.val 2‖ := by
    have he := (div_lt_div_iff₀ (hp 2) (hp 4)).1 hcmp4
    simpa only [one_mul] using he
  have hall (i : Fin 5) : ‖v.val i‖<1 := by
    fin_cases i
    · exact o.strict0
    · exact o.strict1
    · exact hs2
    · exact lt_trans hl3 hs2
    · exact lt_trans hl4 hs2
  exact ⟨hall,fun i => o.sigma_strict i (hall i),hl3,hl4⟩

#print axioms actual_circle
#print axioms strict_center
#print axioms strict_layers
end C53Lemma17Circle
