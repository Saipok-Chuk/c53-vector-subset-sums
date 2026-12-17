import C53Lemma13Order
import C53ActualGraphFrames
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! Lemma 13, The feasible circle (p5.tex). We use the already verified
rational parametrization of exactly the same circle. Its angular speed at
zero is 2, so its symmetric second-order coefficient is twice the angular
second derivative. No derivative or local-feasibility input is assumed
in the final theorems. -/
open scoped BigOperators Topology
open Filter Set
noncomputable section
namespace C53Lemma13Circle
open C53Reduction C53Existence C53KKT C53GraphLift
open C53GraphGeometry C53GraphArcs C53ActualGraphFrames C53Lemma13Order
abbrev Z := ZeroSum E3
set_option maxHeartbeats 8000000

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

/-- The paper's cross product c × y, in the existing coordinate model. -/
def cross (c y : V3) : V3 :=
  ![c 1*y 2-c 2*y 1,c 2*y 0-c 0*y 2,c 0*y 1-c 1*y 0]

def J (c y : V3) (h : ℝ) : V3 := (1/h) • cross c y

/-- The normalized quarter-turn has the same radius and is perpendicular
both to the axis and to y. The last identity is the Gram determinant. -/
theorem quarter_turn (c y B : V3) (h : ℝ) (hh : 0<h)
    (hc : C53GraphGeometry.sq c=h^2) (hy : dot y c=0) :
    C53GraphGeometry.sq (J c y h)=C53GraphGeometry.sq y ∧ dot y (J c y h)=0 ∧
    dot (J c y h) c=0 ∧
    (dot (J c y h) B)^2=C53GraphGeometry.sq y*(C53GraphGeometry.sq B-(dot c B)^2/h^2)-(dot y B)^2 := by
  have hcy : dot c y=0 := by rw [dot_symm c y,hy]
  have hcross : C53GraphGeometry.sq (cross c y)=C53GraphGeometry.sq c*C53GraphGeometry.sq y-(dot c y)^2 := by
    simp [sq3,dot3,cross] <;> ring
  have horth1 : dot y (cross c y)=0 := by
    simp [dot3,cross] <;> ring
  have horth2 : dot (cross c y) c=0 := by
    simp [dot3,cross] <;> ring
  have hgram : (dot (cross c y) B)^2=
      C53GraphGeometry.sq c*C53GraphGeometry.sq y*C53GraphGeometry.sq B
      +2*dot c y*dot c B*dot y B-C53GraphGeometry.sq c*(dot y B)^2
      -C53GraphGeometry.sq y*(dot c B)^2-C53GraphGeometry.sq B*(dot c y)^2 := by
    simp [dot3,sq3,cross] <;> ring
  have hsqJ : C53GraphGeometry.sq (J c y h)=(1/h)^2*C53GraphGeometry.sq (cross c y) := by
    simp only [J,sq3,Pi.smul_apply,smul_eq_mul]
    ring
  have hJ (D : V3) : dot (J c y h) D=(1/h)*dot (cross c y) D := by
    simp only [J,dot3,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [hsqJ,hcross,hc,hcy]
    field_simp [hh.ne'] <;> ring
  · rw [dot_symm y (J c y h),hJ,dot_symm (cross c y) y,horth1,mul_zero]
  · rw [hJ,horth2,mul_zero]
  · rw [hJ,show ((1/h)*dot (cross c y) B)^2=(1/h)^2*(dot (cross c y) B)^2 by ring,hgram,hc,hcy]
    field_simp [hh.ne'] <;> ring

/-- The physical moving length on the circle. -/
def moving (y j B : V3) (s : ℝ) : ℝ := Real.sqrt (C53GraphGeometry.sq (rot y j s-B))

private theorem continuous_sq (f : ℝ → V3) (hf : Continuous f) :
    Continuous (fun s => C53GraphGeometry.sq (f s)) := by
  simp only [sq3]
  fun_prop

theorem moving_continuous (y j B : V3) : Continuous (moving y j B) := by
  unfold moving
  have hf : Continuous (fun s => rot y j s-B) := (continuous_rot y j).sub continuous_const
  exact Real.continuous_sqrt.comp (continuous_sq _ hf)

theorem moving_sq (y j B : V3) (he : C53GraphGeometry.sq j=C53GraphGeometry.sq y)
    (ho : dot y j=0) (s : ℝ) :
    (moving y j B s)^2=(moving y j B 0)^2+4*s*(s*dot y B-dot j B)/(1+s^2) := by
  have hden : 1+s^2≠0 := by positivity
  have hnorm := rot_sq y j he.symm ho s
  have hdot : dot (rot y j s) B=rc s*dot y B+rs s*dot j B := by
    simp only [dot3,rot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hsub (u : V3) : C53GraphGeometry.sq (u-B)=C53GraphGeometry.sq u+C53GraphGeometry.sq B-2*dot u B := by
    simp only [sq3,dot3,Pi.sub_apply]
    ring
  have hms (a : ℝ) : (moving y j B a)^2=C53GraphGeometry.sq (rot y j a-B) :=
    Real.sq_sqrt (sq_nonneg_raw _)
  rw [hms s,hms 0,rot_zero,hsub (rot y j s),hsub y,hnorm,hdot]
  unfold rc rs
  field_simp [hden] <;> ring

/-- Exact difference quotient and continuous second-order remainder for
squared-length change 4s(sσ−j)/(1+s²). At zero the remainder equals twice
the angular second derivative in the manuscript. -/
def slope (n : ℝ → ℝ) (p σ j s : ℝ) : ℝ := 4*(s*σ-j)/((1+s^2)*(n s+p))
def rem (n : ℝ → ℝ) (p σ j s : ℝ) : ℝ :=
  (4*(σ+s*j)/(1+s^2)-(slope n p σ j s)^2)/(2*p)

theorem moving_expansion (n : ℝ → ℝ) (p σ j : ℝ) (hp : 0<p)
    (hn : ∀ s, 0≤n s)
    (he : ∀ s, (n s)^2=p^2+4*s*(s*σ-j)/(1+s^2)) (s : ℝ) :
    n s=p-(2*j/p)*s+s^2*rem n p σ j s := by
  have hd : n s+p≠0 := ne_of_gt (by linarith only [hn s,hp])
  have hden : 1+s^2≠0 := by positivity
  have hdiff : n s-p=s*slope n p σ j s := by
    unfold slope
    rw [← mul_div_assoc]
    apply (eq_div_iff (mul_ne_zero hden hd)).2
    have h := he s
    have h1 := (eq_div_iff hden).1 (show (n s)^2-p^2=4*s*(s*σ-j)/(1+s^2) by linarith only [h])
    nlinarith only [h1]
  have hsq : (n s)^2-p^2=2*p*s*slope n p σ j s+s^2*(slope n p σ j s)^2 := by
    calc
      _ = (n s-p)*(2*p+(n s-p)) := by ring
      _ = _ := by rw [hdiff]; ring
  have hlin : 4*s*(s*σ-j)/(1+s^2)+4*j*s=4*s^2*(σ+s*j)/(1+s^2) := by
    field_simp [hden] <;> ring
  have hh : 2*p*(n s-p)+4*j*s=s^2*(4*(σ+s*j)/(1+s^2)-(slope n p σ j s)^2) := by
    have h := he s
    have h1 := congrArg (fun x : ℝ => 2*p*x) hdiff
    have h2 : s^2*(4*(σ+s*j)/(1+s^2))=4*s^2*(σ+s*j)/(1+s^2) := by ring
    nlinarith only [h,h1,hsq,hlin,h2]
  unfold rem
  apply sub_eq_zero.mp
  have hh' : 2*p*(n s-(p-(2*j/p)*s+s^2*((4*(σ+s*j)/(1+s^2)-(slope n p σ j s)^2)/(2*p))))=0 := by
    calc
      _ = 2*p*(n s-p)+4*j*s-s^2*(4*(σ+s*j)/(1+s^2)-(slope n p σ j s)^2) := by
        field_simp [hp.ne',hden] <;> ring
      _ = 0 := sub_eq_zero.mpr hh
  exact (mul_eq_zero.mp hh').resolve_left (by positivity)

theorem rem_continuous (n : ℝ → ℝ) (p σ j : ℝ) (hp : 0<p)
    (hn : n 0=p) (hc : ContinuousAt n 0) : ContinuousAt (rem n p σ j) 0 := by
  have hden : ContinuousAt (fun s : ℝ => 1+s^2) 0 := by fun_prop
  have hden0 : 1+(0:ℝ)^2 ≠ 0 := by norm_num
  have hnp : ContinuousAt (fun s : ℝ => n s+p) 0 := hc.add continuousAt_const
  have hnp0 : n 0+p ≠ 0 := by
    rw [hn]
    exact ne_of_gt (add_pos hp hp)
  have hprod : ContinuousAt (fun s : ℝ => (1+s^2)*(n s+p)) 0 := hden.mul hnp
  have hprod0 : (1+(0:ℝ)^2)*(n 0+p) ≠ 0 := mul_ne_zero hden0 hnp0
  have ha : ContinuousAt (fun s : ℝ => 4*(σ+s*j)) 0 := by fun_prop
  have hb : ContinuousAt (fun s : ℝ => 4*(s*σ-j)) 0 := by fun_prop
  have hfirst : ContinuousAt (fun s : ℝ => 4*(σ+s*j)/(1+s^2)) 0 :=
    ha.div hden hden0
  have hsecond : ContinuousAt (slope n p σ j) 0 :=
    hb.div hprod hprod0
  have hconst : ContinuousAt (fun _ : ℝ => 2*p) 0 := continuousAt_const
  have hconst0 : 2*p ≠ 0 := mul_ne_zero (by norm_num) hp.ne'
  unfold rem
  exact (hfirst.sub (hsecond.pow 2)).div hconst hconst0

theorem rem_zero (n : ℝ → ℝ) (p σ j : ℝ) (hp : 0<p) (hn : n 0=p) :
    rem n p σ j 0=2*(σ/p-j^2/p^3) := by
  simp [rem,slope,hn]
  field_simp [hp.ne'] <;> ring

/-- A two-sided local maximum forces the sum of angular second
 derivatives to be nonpositive. Symmetric differences cancel the linear
 terms exactly, without needing a differentiability API. -/
theorem local_circle_curvature (n m : ℝ → ℝ) (p q σ ω j k : ℝ)
    (hp : 0<p) (hq : 0<q) (hn : n 0=p) (hm : m 0=q)
    (hnn : ∀ s, 0≤n s) (hmm : ∀ s, 0≤m s)
    (hc : ContinuousAt n 0) (hd : ContinuousAt m 0)
    (he : ∀ s, (n s)^2=p^2+4*s*(s*σ-j)/(1+s^2))
    (hf : ∀ s, (m s)^2=q^2+4*s*(s*ω-k)/(1+s^2))
    (hmax : ∀ᶠ s in 𝓝 (0:ℝ), n s+m s≤p+q) :
    (σ/p-j^2/p^3)+(ω/q-k^2/q^3)≤0 := by
  let R := rem n p σ j
  let S := rem m q ω k
  have hR : ContinuousAt R 0 := rem_continuous n p σ j hp hn hc
  have hS : ContinuousAt S 0 := rem_continuous m q ω k hq hm hd
  have hneg : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    have hnegc : ContinuousAt (fun s : ℝ => -s) 0 := continuous_neg.continuousAt
    simpa only [neg_zero] using hnegc.tendsto
  have hmaxneg := hneg.eventually hmax
  change ∀ᶠ s in 𝓝 (0:ℝ), n (-s)+m (-s)≤p+q at hmaxneg
  let T := fun s : ℝ => R s+S s+R (-s)+S (-s)
  have hcT : ContinuousAt T 0 := by
    have hnegc : ContinuousAt (fun s : ℝ => -s) 0 := continuous_neg.continuousAt
    have hR' : ContinuousAt R (-(0:ℝ)) := by simpa only [neg_zero] using hR
    have hS' : ContinuousAt S (-(0:ℝ)) := by simpa only [neg_zero] using hS
    have hRn : ContinuousAt (fun s : ℝ => R (-s)) 0 := hR'.comp hnegc
    have hSn : ContinuousAt (fun s : ℝ => S (-s)) 0 := hS'.comp hnegc
    exact ((hR.add hS).add hRn).add hSn
  by_contra! hbad
  have hT0 : 0<T 0 := by
    dsimp [T,R,S]
    simp only [neg_zero,rem_zero n p σ j hp hn,rem_zero m q ω k hq hm]
    linarith only [hbad]
  have hpos : ∀ᶠ s in 𝓝 (0:ℝ), 0<T s := hcT.tendsto.eventually (Ioi_mem_nhds hT0)
  have hall : ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, False := by
    filter_upwards [hpos.filter_mono nhdsWithin_le_nhds,hmax.filter_mono nhdsWithin_le_nhds,
      hmaxneg.filter_mono nhdsWithin_le_nhds,(self_mem_nhdsWithin : ∀ᶠ s in 𝓝[Set.Ioi (0:ℝ)] 0, s∈Set.Ioi (0:ℝ))] with s hs ha hb hsp
    have h1 := moving_expansion n p σ j hp hnn he s
    have h2 := moving_expansion m q ω k hq hmm hf s
    have h3 := moving_expansion n p σ j hp hnn he (-s)
    have h4 := moving_expansion m q ω k hq hmm hf (-s)
    change 0<s at hsp
    have hprod := mul_pos (sq_pos_of_pos hsp) hs
    change 0<s^2*(rem n p σ j s+rem m q ω k s+rem n p σ j (-s)+rem m q ω k (-s)) at hprod
    nlinarith only [h1,h2,h3,h4,ha,hb,hprod]
  obtain ⟨s,hs⟩ := hall.exists
  exact hs

/-- An actual path circle, including the second-order inequality at the
maximum. The frame, axis normalization, and local feasibility are proved
from the graph and the preceding singleton layer, not assumed. -/
theorem actual_circle (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=path) (o : OrderedPath v) :
    ∃ A B c y j : V3,
      raw v=pathTuple A B c y ∧
      dot y c=0 ∧ C53GraphGeometry.sq y=1-C53GraphGeometry.sq c/4 ∧
      j=J c y ‖v.val 2‖ ∧ C53GraphGeometry.sq j=C53GraphGeometry.sq y ∧ dot y j=0 ∧ dot j c=0 ∧
      dot c A=(1-‖v.val 0‖^2)/2 ∧ dot c B=(1-‖v.val 4‖^2)/2 ∧
      C53GraphGeometry.sq A=1-‖v.val 2‖^2/4-(1-‖v.val 0‖^2)/2 ∧
      C53GraphGeometry.sq B=1-‖v.val 2‖^2/4-(1-‖v.val 4‖^2)/2 ∧
      (dot y B/‖v.val 1‖-(dot j B)^2/‖v.val 1‖^3)+
        (-dot y A/‖v.val 3‖-(dot j A)^2/‖v.val 3‖^3)≤0 := by
  obtain ⟨A,B,c,y,href,hy,hR,hcA,hcB,hA,hB⟩ := path_frame v hg
  have hp := C53FeasibleFamily.positive_at_maximum v.val hm
  have hc : c=raw v 2 := by
    have hh := congrFun href (2:Fin 5)
    simpa [pathTuple] using hh.symm
  have hc2 : C53GraphGeometry.sq c=‖v.val 2‖^2 := by rw [hc,normraw]
  let j := J c y ‖v.val 2‖
  obtain ⟨hj,hyj,hjc,_⟩ := quarter_turn c y B ‖v.val 2‖ (hp 2) hc2 hy
  change C53GraphGeometry.sq j=C53GraphGeometry.sq y at hj
  change dot y j=0 at hyj
  change dot j c=0 at hjc
  let w := fun s : ℝ => pathTuple A B c (rot y j s)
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
    all_goals simp [w,pathTuple] <;> fun_prop
  have single (s : ℝ) (i : Fin 5) : ‖W s i‖^2=C53GraphGeometry.sq (w s i) := norm_sq_raw _
  have pair (s : ℝ) (i k : Fin 5) : ‖W s i+W s k‖^2=C53GraphGeometry.sq (w s i+w s k) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [W,C53GraphGeometry.sq,dot,pow_two]
  have htotal (s : ℝ) : total (W s)=0 := by
    ext k
    have hz := congrFun (path_zero A B c (rot y j s)) k
    change (∑ i : Fin 5,W s i) k=0
    simpa [W,w,sum5,Pi.add_apply,Pi.zero_apply] using hz
  have fixed0 (s : ℝ) : W s 0=v.val 0 := by rw [← hW0] <;> rfl
  have fixed2 (s : ℝ) : W s 2=v.val 2 := by rw [← hW0] <;> rfl
  have fixed4 (s : ℝ) : W s 4=v.val 4 := by rw [← hW0] <;> rfl
  have active (s : ℝ) : C53GraphGeometry.sq (w s 0+w s 3)=1 ∧
      C53GraphGeometry.sq (w s 1+w s 4)=1 ∧
      w s 0+w s 2=w 0 0+w 0 2 ∧ w s 0+w s 4=w 0 0+w 0 4 ∧
      w s 2+w s 4=w 0 2+w 0 4 ∧ w s 1+w s 3=w 0 1+w 0 3 := by
    obtain ⟨hplus,hminus⟩ := circle_pair_preservation y j c hj.symm hyj hy hjc (by linarith only [hR]) s
    have he := path_active_equalities A B c y (rot y j s) hplus hminus
    dsimp only at he
    simpa only [w,rot_zero] using (⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1⟩ :
      C53GraphGeometry.sq (pathTuple A B c (rot y j s) 0+pathTuple A B c (rot y j s) 3)=1 ∧
      C53GraphGeometry.sq (pathTuple A B c (rot y j s) 1+pathTuple A B c (rot y j s) 4)=1 ∧
      pathTuple A B c (rot y j s) 0+pathTuple A B c (rot y j s) 2=pathTuple A B c y 0+pathTuple A B c y 2 ∧
      pathTuple A B c (rot y j s) 0+pathTuple A B c (rot y j s) 4=pathTuple A B c y 0+pathTuple A B c y 4 ∧
      pathTuple A B c (rot y j s) 2+pathTuple A B c (rot y j s) 4=pathTuple A B c y 2+pathTuple A B c y 4 ∧
      pathTuple A B c (rot y j s) 1+pathTuple A B c (rot y j s) 3=pathTuple A B c y 1+pathTuple A B c y 3)
  have active_preserved (s : ℝ) (i k : Fin 5) (hik : i≠k) (h : path i k=false) :
      C53GraphGeometry.sq (w s i+w s k)=C53GraphGeometry.sq (w 0 i+w 0 k) := by
    obtain ⟨a03,a14,a02,a04,a24,a13⟩ := active s
    obtain ⟨b03,b14,_,_,_,_⟩ := active 0
    have e03 := a03.trans b03.symm
    have e14 := a14.trans b14.symm
    have e02 := congrArg C53GraphGeometry.sq a02
    have e04 := congrArg C53GraphGeometry.sq a04
    have e24 := congrArg C53GraphGeometry.sq a24
    have e13 := congrArg C53GraphGeometry.sq a13
    fin_cases i <;> fin_cases k
    all_goals first
      | exact (hik rfl).elim
      | exact e03
      | exact e14
      | exact e02
      | exact e04
      | exact e24
      | exact e13
      | exact (by change C53GraphGeometry.sq (w s 3+w s 0)=C53GraphGeometry.sq (w 0 3+w 0 0); rw [add_comm (w s 3) (w s 0),add_comm (w 0 3) (w 0 0)]; exact e03)
      | exact (by change C53GraphGeometry.sq (w s 4+w s 1)=C53GraphGeometry.sq (w 0 4+w 0 1); rw [add_comm (w s 4) (w s 1),add_comm (w 0 4) (w 0 1)]; exact e14)
      | exact (by change C53GraphGeometry.sq (w s 2+w s 0)=C53GraphGeometry.sq (w 0 2+w 0 0); rw [add_comm (w s 2) (w s 0),add_comm (w 0 2) (w 0 0)]; exact e02)
      | exact (by change C53GraphGeometry.sq (w s 4+w s 0)=C53GraphGeometry.sq (w 0 4+w 0 0); rw [add_comm (w s 4) (w s 0),add_comm (w 0 4) (w 0 0)]; exact e04)
      | exact (by change C53GraphGeometry.sq (w s 4+w s 2)=C53GraphGeometry.sq (w 0 4+w 0 2); rw [add_comm (w s 4) (w s 2),add_comm (w 0 4) (w 0 2)]; exact e24)
      | exact (by change C53GraphGeometry.sq (w s 3+w s 1)=C53GraphGeometry.sq (w 0 3+w 0 1); rw [add_comm (w s 3) (w s 1),add_comm (w 0 3) (w 0 1)]; exact e13)
      | exfalso; revert h; decide
  have single_near (i : Fin 5) : ∀ᶠ s in 𝓝 (0:ℝ), ‖W s i‖≤1 := by
    by_cases hi : i=2
    · subst i
      exact Filter.Eventually.of_forall (fun s => by rw [fixed2]; exact hm.1.2.1 2)
    · have hstrict : ‖v.val i‖<1 := by
        fin_cases i
        · exact o.strict0
        · exact o.strict1
        · exact (hi rfl).elim
        · exact o.strict3
        · exact o.strict4
      have hb : C53GraphGeometry.sq (w 0 i)<1 := by rw [← single,hW0]; exact sq_strict _ hstrict
      have hh := strict_constraint_persists _ (continuous_sq _ (wcont i)).continuousAt hb
      filter_upwards [hh] with s hs
      exact norm_bound _ (by rw [single]; exact hs.le)
  have pair_near (i k : Fin 5) : ∀ᶠ s in 𝓝 (0:ℝ), i≠k → ‖W s i+W s k‖≤1 := by
    by_cases hik : i=k
    · exact Filter.Eventually.of_forall (fun _ h => (h hik).elim)
    · by_cases h : path i k=false
      · exact Filter.Eventually.of_forall (fun s _ => norm_bound _ (by
          rw [pair,active_preserved s i k hik h,← pair,hW0]
          exact sq_bound _ (hm.1.2.2 i k hik)))
      · have ht : actualGraph v i k=true := by
          rw [hg]
          have bool_true (b : Bool) (hb : b ≠ false) : b = true := by
            cases b with
            | false => exact (hb rfl).elim
            | true => rfl
          exact bool_true (path i k) h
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
  have moving1 (s : ℝ) : moving y j B s=‖W s 1‖ := by
    unfold moving
    have he := single s 1
    change ‖W s 1‖^2=C53GraphGeometry.sq (rot y j s-B) at he
    rw [← he,Real.sqrt_sq (norm_nonneg _)]
  have moving3 (s : ℝ) : moving y j (-A) s=‖W s 3‖ := by
    unfold moving
    have he := single s 3
    change ‖W s 3‖^2=C53GraphGeometry.sq (-rot y j s-A) at he
    have he' : C53GraphGeometry.sq (rot y j s-(-A))=C53GraphGeometry.sq (-rot y j s-A) := by
      simp only [sq3,Pi.sub_apply,Pi.neg_apply]
      ring
    rw [he',← he,Real.sqrt_sq (norm_nonneg _)]
  let p := ‖v.val 1‖
  let q := ‖v.val 3‖
  have hn : moving y j B 0=p := by rw [moving1,hW0]
  have hq : moving y j (-A) 0=q := by rw [moving3,hW0]
  have hmax : ∀ᶠ s in 𝓝 (0:ℝ), moving y j B s+moving y j (-A) s≤p+q := by
    filter_upwards [hfeas] with s hs
    have hh := hm.2 (W s) hs
    simp only [lengthSum,sum5,fixed0,fixed2,fixed4] at hh
    rw [moving1,moving3]
    dsimp [p,q]
    linarith only [hh]
  have hdotneg (x : V3) : dot x (-A)= -dot x A := by
    simp only [dot3,Pi.neg_apply]
    ring
  have hcurv := local_circle_curvature (moving y j B) (moving y j (-A)) p q (dot y B) (dot y (-A)) (dot j B) (dot j (-A))
      (hp 1) (hp 3) hn hq (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
      (moving_continuous y j B).continuousAt (moving_continuous y j (-A)).continuousAt
      (fun s => by rw [moving_sq y j B hj hyj,hn]) (fun s => by rw [moving_sq y j (-A) hj hyj,hq]) hmax
  simp only [hdotneg,neg_sq] at hcurv
  rw [normraw] at hcA hcB hA hB
  rw [hc2] at hA hB
  exact ⟨A,B,c,y,j,href,hy,hR,rfl,hj,hyj,hjc,hcA,hcB,hA,hB,hcurv⟩

/-- W=A+B is the negative of the active pair 13, as in the paper. -/
theorem frame_W (v : Z) (hg : actualGraph v=path) (A B c y : V3)
    (href : raw v=pathTuple A B c y) : C53GraphGeometry.sq (A+B)=1 := by
  have h := C53ExactGraphInputs.slack_zero v 1 3 (by decide) (by rw [hg]; decide)
  unfold C53Slack.delta at h
  have he := pairraw v 1 3
  rw [href] at he
  change C53GraphGeometry.sq ((y-B)+(-y-A))=‖v.val 1+v.val 3‖^2 at he
  have hh : (y-B)+(-y-A)= -(A+B) := by abel
  rw [hh] at he
  have hn : C53GraphGeometry.sq (-(A+B))=C53GraphGeometry.sq (A+B) := by
    simp only [sq3,Pi.neg_apply]
    ring
  rw [hn] at he
  linarith only [h,he]

/-- The scalar identity 4p³p''=v²/t−p⁴, in the manuscript's angular
normalization. Here σ and j are the two inner products in its proof. -/
theorem angular_curvature (p t R2 B2 σ j u : ℝ) (hp : 0<p) (ht : 0<t)
    (hR : R2=1-t/4) (hB : B2=R2-u/2) (hL : p^2=R2+B2-2*σ)
    (hj : j^2=R2*(B2-u^2/(4*t))-σ^2) :
    4*p^3*(σ/p-j^2/p^3)=u^2/t-p^4 := by
  have h1 : p^2*(j/p)^2=j^2 := by field_simp [hp.ne'] <;> ring
  have h2 : p*(σ/p-j^2/p^3)+(j/p)^2=σ := by field_simp [hp.ne'] <;> ring
  exact circle_curvature p (j/p) (σ/p-j^2/p^3) R2 B2 σ (j^2) t u hp ht hB hL hj h1 h2 hR

/-- Excludes the unit center, the last conclusion of the feasible-circle
paragraph. All hypotheses are the actual global maximum and its graph. -/
theorem strict_center (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=path) : ‖v.val 2‖<1 := by
  obtain ⟨o⟩ := actual_ordered_path v hm hg
  obtain ⟨A,B,c,y,j,href,hy,hR,hj,_,_,_,hcA,hcB,hA,hB,hcurv⟩ := actual_circle v hm hg o
  have hpall := C53FeasibleFamily.positive_at_maximum v.val hm
  let h := ‖v.val 2‖
  let p := ‖v.val 1‖
  let q := ‖v.val 3‖
  let r := ‖v.val 0‖
  let s := ‖v.val 4‖
  have hh : 0<h := hpall 2
  have hp : 0<p := hpall 1
  have hq : 0<q := hpall 3
  have hr : 0<r := hpall 0
  have hs : 0<s := hpall 4
  have hc : c=raw v 2 := by simpa [pathTuple] using (congrFun href (2:Fin 5)).symm
  have hc2 : C53GraphGeometry.sq c=h^2 := by rw [hc,normraw]
  have hR' : C53GraphGeometry.sq y=1-h^2/4 := by rw [hc2] at hR; exact hR
  have hlen1 : p^2=C53GraphGeometry.sq y+C53GraphGeometry.sq B-2*dot y B := by
    have he := normraw v 1
    rw [href] at he
    change C53GraphGeometry.sq (y-B)=p^2 at he
    simp only [sq3,dot3,Pi.sub_apply] at he ⊢
    nlinarith only [he]
  have hlen3 : q^2=C53GraphGeometry.sq y+C53GraphGeometry.sq A-2*(-dot y A) := by
    have he := normraw v 3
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
  obtain ⟨_,hslack,_,_⟩ := C53ExactGraphInputs.path_slack v hm hg
  change r^2+h^2+s^2=2 at hslack
  have hpr : p<r := o.length10
  have hqs : q<s := o.length34
  have hp2 : p^2<r^2 := by nlinarith only [mul_pos (sub_pos.mpr hpr) (show 0<r+p by positivity)]
  have hq2 : q^2<s^2 := by nlinarith only [mul_pos (sub_pos.mpr hqs) (show 0<s+q by positivity)]
  rw [hone] at hslack cp cq
  have hr4 : p^4<r^4 := by nlinarith only [mul_pos (sub_pos.mpr hp2) (show 0<r^2+p^2 by positivity)]
  have hs4 : q^4<s^4 := by nlinarith only [mul_pos (sub_pos.mpr hq2) (show 0<s^2+q^2 by positivity)]
  have he1 : 1-s^2=r^2 := by linarith only [hslack]
  have he2 : 1-r^2=s^2 := by linarith only [hslack]
  rw [he1] at cp
  rw [he2] at cq
  norm_num at cp cq
  have pp : 0<dot y B/p-(dot j B)^2/p^3 := by
    by_contra! hbad
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0≤4*p^3 by positivity) hbad
    nlinarith only [hh,cp,hr4]
  have qq : 0< -dot y A/q-(dot j A)^2/q^3 := by
    by_contra! hbad
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0≤4*q^3 by positivity) hbad
    nlinarith only [hh,cq,hs4]
  linarith only [pp,qq,hcurv]

#print axioms quarter_turn
#print axioms moving_sq
#print axioms moving_expansion
#print axioms local_circle_curvature
#print axioms actual_circle
#print axioms frame_W
#print axioms angular_curvature
#print axioms strict_center
end C53Lemma13Circle
