import C53ExactGraphInputs
import C53GraphArcs
import C53MirrorGeometry

/-! Derive the actual coordinate frames used in the five exclusions.
No stationarity or second-variation conclusion is assumed here. -/
open scoped BigOperators
noncomputable section
namespace C53ActualGraphFrames
open C53Reduction C53Existence C53KKT C53GraphLift C53GraphGeometry C53GraphArcs C53ExactGraphInputs
abbrev Z := ZeroSum E3

def raw (v : Z) (i : Fin 5) : V3 := fun k => v.val i k

private theorem raw_total (v : Z) : raw v 0+raw v 1+raw v 2+raw v 3+raw v 4=0 := by
  have hz : total v.val=0 := v.property
  simp only [total,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hz
  funext k
  have hh := congrArg (fun u : E3 => u k) hz
  simp [raw] at hh ⊢
  linarith only [hh]

private theorem active (v : Z) (i j : Fin 5) (hij : i≠j) (h : actualGraph v i j=false) :
    C53GraphGeometry.sq (raw v i+raw v j)=1 := by
  have hs := slack_zero v i j hij h
  unfold C53Slack.delta at hs
  have he : ‖v.val i+v.val j‖^2=C53GraphGeometry.sq (raw v i+raw v j) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [C53GraphGeometry.sq,dot,raw,pow_two]
  linarith only [hs,he]

private theorem sq_neg (x : V3) : C53GraphGeometry.sq (-x)=C53GraphGeometry.sq x := by simp [C53GraphGeometry.sq,dot,Pi.neg_apply]

/-- Both triangle cases: the actual tuple is the paper's four-cross frame,
with the three perpendicular axes and the unit radius identity. -/
theorem triangle_frame (v : Z) (hg : actualGraph v=leaves ∨ actualGraph v=tail) :
    ∃ W D E B : V3, raw v=triangleTuple W D E B ∧
      dot W D=0 ∧ dot W E=0 ∧ dot D E=0 ∧ C53GraphGeometry.sq W+C53GraphGeometry.sq D+C53GraphGeometry.sq E=1 := by
  let W := (-1/2:ℝ) • raw v 0
  let D := (1/2:ℝ) • (raw v 1-raw v 2)
  let E := (1/2:ℝ) • (raw v 3-raw v 4)
  let B := (1/2:ℝ) • (raw v 3+raw v 4)
  have hrepr : raw v=triangleTuple W D E B := by
    funext i k
    have hz := congrFun (raw_total v) k
    simp only [Pi.add_apply,Pi.zero_apply] at hz
    fin_cases i <;> simp [triangleTuple,W,D,E,B,Pi.smul_apply,smul_eq_mul] <;> linarith only [hz]
  have h13 := active v 1 3 (by decide) (by rcases hg with h|h <;> rw [h] <;> decide)
  have h14 := active v 1 4 (by decide) (by rcases hg with h|h <;> rw [h] <;> decide)
  have h23 := active v 2 3 (by decide) (by rcases hg with h|h <;> rw [h] <;> decide)
  have h24 := active v 2 4 (by decide) (by rcases hg with h|h <;> rw [h] <;> decide)
  rw [hrepr] at h13 h14 h23 h24
  have h1 : C53GraphGeometry.sq (W+D+E)=1 := by
    convert h13 using 1 <;> simp [triangleTuple] <;> abel
  have h2 : C53GraphGeometry.sq (W+D-E)=1 := by
    convert h14 using 1 <;> simp [triangleTuple] <;> abel
  have h3 : C53GraphGeometry.sq (W-D+E)=1 := by
    convert h23 using 1 <;> simp [triangleTuple] <;> abel
  have h4 : C53GraphGeometry.sq (W-D-E)=1 := by
    convert h24 using 1 <;> simp [triangleTuple] <;> abel
  exact ⟨W,D,E,B,hrepr,four_cross_frame W D E h1 h2 h3 h4⟩

/-- The path and bull use the same circle after reindexing the two
moving vectors. The parameterization is derived from the tuple itself. -/
private theorem circle_frame_of_pairs (u : Fin 5 → V3)
    (hz : u 0+u 1+u 2+u 3+u 4=0)
    (h02 : C53GraphGeometry.sq (u 0+u 2)=1) (h24 : C53GraphGeometry.sq (u 2+u 4)=1)
    (h03 : C53GraphGeometry.sq (u 0+u 3)=1) (h14 : C53GraphGeometry.sq (u 1+u 4)=1) :
    ∃ A B c y : V3, u=pathTuple A B c y ∧
      dot y c=0 ∧ C53GraphGeometry.sq y=1-C53GraphGeometry.sq c/4 ∧
      dot c A=(1-C53GraphGeometry.sq (u 0))/2 ∧ dot c B=(1-C53GraphGeometry.sq (u 4))/2 ∧
      C53GraphGeometry.sq A=1-C53GraphGeometry.sq c/4-(1-C53GraphGeometry.sq (u 0))/2 ∧
      C53GraphGeometry.sq B=1-C53GraphGeometry.sq c/4-(1-C53GraphGeometry.sq (u 4))/2 := by
  let c := u 2
  let A := u 0+(1/2:ℝ) • c
  let B := u 4+(1/2:ℝ) • c
  let y := u 1+B
  have hrepr : u=pathTuple A B c y := by
    funext i k
    have hh := congrFun hz k
    simp only [Pi.add_apply,Pi.zero_apply] at hh
    fin_cases i <;> simp [pathTuple,A,B,c,y,Pi.smul_apply,smul_eq_mul] <;> linarith only [hh]
  have hm : y-(1/2:ℝ) • c=u 1+u 4 := by dsimp [y,B]; abel
  have hp : y+(1/2:ℝ) • c=-(u 0+u 3) := by
    funext k
    have hh := congrFun hz k
    simp only [Pi.add_apply,Pi.zero_apply] at hh
    simp [y,B,c,Pi.smul_apply,smul_eq_mul]; linarith only [hh]
  obtain ⟨hper,hR⟩ := circle_frame y c (by rw [hp,sq_neg,h03]) (by rw [hm,h14])
  refine ⟨A,B,c,y,hrepr,hper,hR,?_,?_,?_,?_⟩
  all_goals
    simp only [A,B,c,C53GraphGeometry.sq,dot,Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_zero] at h02 h24 ⊢
    <;> nlinarith only [h02,h24]

 theorem path_frame (v : Z) (hg : actualGraph v=path) :
    ∃ A B c y : V3, raw v=pathTuple A B c y ∧
      dot y c=0 ∧ C53GraphGeometry.sq y=1-C53GraphGeometry.sq c/4 ∧
      dot c A=(1-C53GraphGeometry.sq (raw v 0))/2 ∧ dot c B=(1-C53GraphGeometry.sq (raw v 4))/2 ∧
      C53GraphGeometry.sq A=1-C53GraphGeometry.sq c/4-(1-C53GraphGeometry.sq (raw v 0))/2 ∧
      C53GraphGeometry.sq B=1-C53GraphGeometry.sq c/4-(1-C53GraphGeometry.sq (raw v 4))/2 :=
  circle_frame_of_pairs (raw v) (raw_total v)
    (active v 0 2 (by decide) (by rw [hg]; decide))
    (active v 2 4 (by decide) (by rw [hg]; decide))
    (active v 0 3 (by decide) (by rw [hg]; decide))
    (active v 1 4 (by decide) (by rw [hg]; decide))

 theorem bull_frame (v : Z) (hg : actualGraph v=bull) :
    ∃ A B c y : V3, (![raw v 3,raw v 0,raw v 2,raw v 1,raw v 4] : Fin 5→V3)=pathTuple A B c y ∧
      dot y c=0 ∧ C53GraphGeometry.sq y=1-C53GraphGeometry.sq c/4 ∧
      dot c A=(1-C53GraphGeometry.sq (raw v 3))/2 ∧ dot c B=(1-C53GraphGeometry.sq (raw v 4))/2 ∧
      C53GraphGeometry.sq A=1-C53GraphGeometry.sq c/4-(1-C53GraphGeometry.sq (raw v 3))/2 ∧
      C53GraphGeometry.sq B=1-C53GraphGeometry.sq c/4-(1-C53GraphGeometry.sq (raw v 4))/2 := by
  let u : Fin 5→V3 := ![raw v 3,raw v 0,raw v 2,raw v 1,raw v 4]
  have hz : u 0+u 1+u 2+u 3+u 4=0 := by
    calc
      _ = raw v 0+raw v 1+raw v 2+raw v 3+raw v 4 := by simp [u] <;> abel
      _ = 0 := raw_total v
  exact circle_frame_of_pairs u hz
    (active v 3 2 (by decide) (by rw [hg]; decide))
    (active v 2 4 (by decide) (by rw [hg]; decide))
    (active v 3 1 (by decide) (by rw [hg]; decide))
    (active v 0 4 (by decide) (by rw [hg]; decide))

/-- Fork: the six active equations give the actual mirror frame. -/
theorem fork_frame (v : Z) (hg : actualGraph v=fork) :
    ∃ m D y z : V3, raw v=(![m+D,-y-z,m-D,y-m,z-m] : Fin 5→V3) ∧
      C53GraphGeometry.sq m=1/4 ∧ dot D y=0 ∧ dot D z=0 ∧ C53GraphGeometry.sq y+C53GraphGeometry.sq D=1 ∧ C53GraphGeometry.sq z=C53GraphGeometry.sq y ∧ C53GraphGeometry.sq (m+y)=1 := by
  let m := (1/2:ℝ) • (raw v 0+raw v 2)
  let D := (1/2:ℝ) • (raw v 0-raw v 2)
  let y := m+raw v 3
  let z := m+raw v 4
  have hrepr : raw v=(![m+D,-y-z,m-D,y-m,z-m] : Fin 5→V3) := by
    funext i k
    have hz := congrFun (raw_total v) k
    simp only [Pi.add_apply,Pi.zero_apply] at hz
    fin_cases i <;> simp [m,D,y,z,Pi.smul_apply,smul_eq_mul] <;> linarith only [hz]
  have h02 := active v 0 2 (by decide) (by rw [hg]; decide)
  have h03 := active v 0 3 (by decide) (by rw [hg]; decide)
  have h23 := active v 2 3 (by decide) (by rw [hg]; decide)
  have h04 := active v 0 4 (by decide) (by rw [hg]; decide)
  have h24 := active v 2 4 (by decide) (by rw [hg]; decide)
  have h14 := active v 1 4 (by decide) (by rw [hg]; decide)
  rw [hrepr] at h02 h03 h23 h04 h24 h14
  have h1 : C53GraphGeometry.sq (y+D)=1 := by convert h03 using 1 <;> simp <;> abel
  have h2 : C53GraphGeometry.sq (y-D)=1 := by convert h23 using 1 <;> simp <;> abel
  have h3 : C53GraphGeometry.sq (z+D)=1 := by convert h04 using 1 <;> simp <;> abel
  have h4 : C53GraphGeometry.sq (z-D)=1 := by convert h24 using 1 <;> simp <;> abel
  obtain ⟨hy,hyR⟩ := C53MirrorGeometry.mirror_pair D y h1 h2
  obtain ⟨hz,hzR⟩ := C53MirrorGeometry.mirror_pair D z h3 h4
  refine ⟨m,D,y,z,hrepr,?_,hy,hz,hyR,by linarith only [hyR,hzR],?_⟩
  · simp [C53GraphGeometry.sq,dot,Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.add_apply,Pi.sub_apply] at h02 ⊢
    nlinarith only [h02]
  · have hh : C53GraphGeometry.sq (-(m+y))=1 := by convert h14 using 1 <;> simp <;> abel
    simpa only [sq_neg] using hh

#print axioms triangle_frame
#print axioms path_frame
#print axioms bull_frame
#print axioms fork_frame
end C53ActualGraphFrames
