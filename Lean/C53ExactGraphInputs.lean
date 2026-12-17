import C53GraphLift
import C53GraphGeometry
import Mathlib.Tactic.LinearCombination

/-! Actual graph inputs for paper Lemmas 13–17. These lemmas connect
strictly inactive pairs to the slack and first-order stress calculations.
They do NOT yet prove the continuous exclusions. -/
open scoped BigOperators Matrix
noncomputable section
namespace C53ExactGraphInputs
open C53Reduction C53Existence C53KKT C53ForbiddenGraphs C53KernelClosure
open C53GraphLift C53Slack C53StressInputs
abbrev I := Fin 5
abbrev Z := ZeroSum E3

private theorem delta_nonneg (v : Z) (hv : v.val∈zeroBody) (i j : I) (hij : i≠j) :
    0≤delta v.val i j := by
  have h := hv.2.2 i j hij
  unfold delta
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤1+‖v.val i+v.val j‖ by positivity)]

/-- Strictness and zero slack are derived from the actual graph, rather
than provided separately as arithmetic assumptions. -/
theorem slack_positive (v : Z) (hv : v.val∈zeroBody) (i j : I)
    (h : actualGraph v i j=true) : 0<delta v.val i j := by
  obtain ⟨hne,hi⟩ := (edge_iff v i j).1 h
  have h0 := delta_nonneg v hv i j hne
  have h1 : delta v.val i j≠0 := by
    intro hzero
    apply hi
    unfold delta at hzero
    linarith
  exact lt_of_le_of_ne h0 (Ne.symm h1)

theorem slack_zero (v : Z) (i j : I) (hij : i≠j) (h : actualGraph v i j=false) :
    delta v.val i j=0 := by
  by_contra hn
  have hi : inactive v i j := by
    intro he
    apply hn
    simp [delta,he]
  have hh := (edge_iff v i j).2 ⟨hij,hi⟩
  rw [h] at hh
  contradiction

/-- Normalize finite sums to numeral indices before rewriting. -/
private theorem sum5_numerals {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4)))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;> rfl

/-- The five degree expansions in the exact unordered-pair convention. -/
private theorem degrees (v : Z) :
    degree v.val 0=delta v.val 0 1+delta v.val 0 2+delta v.val 0 3+delta v.val 0 4 ∧
    degree v.val 1=delta v.val 0 1+delta v.val 1 2+delta v.val 1 3+delta v.val 1 4 ∧
    degree v.val 2=delta v.val 0 2+delta v.val 1 2+delta v.val 2 3+delta v.val 2 4 ∧
    degree v.val 3=delta v.val 0 3+delta v.val 1 3+delta v.val 2 3+delta v.val 3 4 ∧
    degree v.val 4=delta v.val 0 4+delta v.val 1 4+delta v.val 2 4+delta v.val 3 4 := by
  classical
  have h0 := Finset.sum_erase_add (Finset.univ : Finset I) (fun j => delta v.val 0 j) (Finset.mem_univ (0:I))
  change degree v.val 0+delta v.val 0 0=(∑ j : I, delta v.val 0 j) at h0
  simp only [sum5_numerals] at h0
  have h1 := Finset.sum_erase_add (Finset.univ : Finset I) (fun j => delta v.val 1 j) (Finset.mem_univ (1:I))
  change degree v.val 1+delta v.val 1 1=(∑ j : I, delta v.val 1 j) at h1
  simp only [sum5_numerals] at h1
  rw [delta_symm v.val 1 0] at h1
  have h2 := Finset.sum_erase_add (Finset.univ : Finset I) (fun j => delta v.val 2 j) (Finset.mem_univ (2:I))
  change degree v.val 2+delta v.val 2 2=(∑ j : I, delta v.val 2 j) at h2
  simp only [sum5_numerals] at h2
  rw [delta_symm v.val 2 0] at h2
  rw [delta_symm v.val 2 1] at h2
  have h3 := Finset.sum_erase_add (Finset.univ : Finset I) (fun j => delta v.val 3 j) (Finset.mem_univ (3:I))
  change degree v.val 3+delta v.val 3 3=(∑ j : I, delta v.val 3 j) at h3
  simp only [sum5_numerals] at h3
  rw [delta_symm v.val 3 0] at h3
  rw [delta_symm v.val 3 1] at h3
  rw [delta_symm v.val 3 2] at h3
  have h4 := Finset.sum_erase_add (Finset.univ : Finset I) (fun j => delta v.val 4 j) (Finset.mem_univ (4:I))
  change degree v.val 4+delta v.val 4 4=(∑ j : I, delta v.val 4 j) at h4
  simp only [sum5_numerals] at h4
  rw [delta_symm v.val 4 0] at h4
  rw [delta_symm v.val 4 1] at h4
  rw [delta_symm v.val 4 2] at h4
  rw [delta_symm v.val 4 3] at h4
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [h0,h1,h2,h3,h4]

private theorem slack_total (v : Z) : T v.val=delta v.val 0 1+delta v.val 0 2+delta v.val 0 3+delta v.val 0 4+delta v.val 1 2+delta v.val 1 3+delta v.val 1 4+delta v.val 2 3+delta v.val 2 4+delta v.val 3 4 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := degrees v
  unfold T
  simp only [sum5_numerals]
  linarith only [h0,h1,h2,h3,h4]

/-- Exact slack relations for the canonical path graph. -/
theorem path_slack (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val) (hg : actualGraph v=path) :
    x v.val 1+x v.val 3=(4-T v.val)/3 ∧
    x v.val 0+x v.val 2+x v.val 4=2 ∧
    x v.val 0-x v.val 1=delta v.val 1 2 ∧
    x v.val 4-x v.val 3=delta v.val 2 3 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := degrees v
  have ht := slack_total v
  have hxs := (slack_identities v.val hm.1.1).2
  have hx0 := hxs 0
  have hx1 := hxs 1
  have hx2 := hxs 2
  have hx3 := hxs 3
  have hx4 := hxs 4
  have hz02 := slack_zero v 0 2 (by decide) (by rw [hg]; decide)
  have hz03 := slack_zero v 0 3 (by decide) (by rw [hg]; decide)
  have hz04 := slack_zero v 0 4 (by decide) (by rw [hg]; decide)
  have hz13 := slack_zero v 1 3 (by decide) (by rw [hg]; decide)
  have hz14 := slack_zero v 1 4 (by decide) (by rw [hg]; decide)
  have hz24 := slack_zero v 2 4 (by decide) (by rw [hg]; decide)
  repeat' constructor
  all_goals linarith only [h0,h1,h2,h3,h4,ht,hx0,hx1,hx2,hx3,hx4,hz02,hz03,hz04,hz13,hz14,hz24]

/-- Exact slack relations for the canonical fork graph. -/
theorem fork_slack (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val) (hg : actualGraph v=fork) :
    x v.val 0+x v.val 2+x v.val 3=2 ∧
    x v.val 1+x v.val 4=(4-T v.val)/3 ∧
    x v.val 4-x v.val 3=delta v.val 1 3 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := degrees v
  have ht := slack_total v
  have hxs := (slack_identities v.val hm.1.1).2
  have hx0 := hxs 0
  have hx1 := hxs 1
  have hx2 := hxs 2
  have hx3 := hxs 3
  have hx4 := hxs 4
  have hz02 := slack_zero v 0 2 (by decide) (by rw [hg]; decide)
  have hz03 := slack_zero v 0 3 (by decide) (by rw [hg]; decide)
  have hz04 := slack_zero v 0 4 (by decide) (by rw [hg]; decide)
  have hz14 := slack_zero v 1 4 (by decide) (by rw [hg]; decide)
  have hz23 := slack_zero v 2 3 (by decide) (by rw [hg]; decide)
  have hz24 := slack_zero v 2 4 (by decide) (by rw [hg]; decide)
  repeat' constructor
  all_goals linarith only [h0,h1,h2,h3,h4,ht,hx0,hx1,hx2,hx3,hx4,hz02,hz03,hz04,hz14,hz23,hz24]

/-- Exact slack relations for the canonical leaves graph. -/
theorem leaves_slack (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val) (hg : actualGraph v=leaves) :
    x v.val 3-x v.val 0=delta v.val 0 1+delta v.val 0 2+delta v.val 0 4 ∧
    x v.val 4-x v.val 0=delta v.val 0 1+delta v.val 0 2+delta v.val 0 3 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := degrees v
  have ht := slack_total v
  have hxs := (slack_identities v.val hm.1.1).2
  have hx0 := hxs 0
  have hx1 := hxs 1
  have hx2 := hxs 2
  have hx3 := hxs 3
  have hx4 := hxs 4
  have hz13 := slack_zero v 1 3 (by decide) (by rw [hg]; decide)
  have hz14 := slack_zero v 1 4 (by decide) (by rw [hg]; decide)
  have hz23 := slack_zero v 2 3 (by decide) (by rw [hg]; decide)
  have hz24 := slack_zero v 2 4 (by decide) (by rw [hg]; decide)
  have hz34 := slack_zero v 3 4 (by decide) (by rw [hg]; decide)
  repeat' constructor
  all_goals linarith only [h0,h1,h2,h3,h4,ht,hx0,hx1,hx2,hx3,hx4,hz13,hz14,hz23,hz24,hz34]

/-- Exact slack relations for the canonical tail graph. -/
theorem tail_slack (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val) (hg : actualGraph v=tail) :
    x v.val 4-x v.val 3=delta v.val 0 3 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := degrees v
  have ht := slack_total v
  have hxs := (slack_identities v.val hm.1.1).2
  have hx0 := hxs 0
  have hx1 := hxs 1
  have hx2 := hxs 2
  have hx3 := hxs 3
  have hx4 := hxs 4
  have hz04 := slack_zero v 0 4 (by decide) (by rw [hg]; decide)
  have hz13 := slack_zero v 1 3 (by decide) (by rw [hg]; decide)
  have hz14 := slack_zero v 1 4 (by decide) (by rw [hg]; decide)
  have hz23 := slack_zero v 2 3 (by decide) (by rw [hg]; decide)
  have hz24 := slack_zero v 2 4 (by decide) (by rw [hg]; decide)
  repeat' constructor
  all_goals linarith only [h0,h1,h2,h3,h4,ht,hx0,hx1,hx2,hx3,hx4,hz04,hz13,hz14,hz23,hz24]

/-- Exact slack relations for the canonical bull graph. -/
theorem bull_slack (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val) (hg : actualGraph v=bull) :
    x v.val 3-x v.val 0=delta v.val 0 1+delta v.val 0 2 ∧
    x v.val 4-x v.val 1=delta v.val 0 1+delta v.val 1 2 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := degrees v
  have ht := slack_total v
  have hxs := (slack_identities v.val hm.1.1).2
  have hx0 := hxs 0
  have hx1 := hxs 1
  have hx2 := hxs 2
  have hx3 := hxs 3
  have hx4 := hxs 4
  have hz04 := slack_zero v 0 4 (by decide) (by rw [hg]; decide)
  have hz13 := slack_zero v 1 3 (by decide) (by rw [hg]; decide)
  have hz23 := slack_zero v 2 3 (by decide) (by rw [hg]; decide)
  have hz24 := slack_zero v 2 4 (by decide) (by rw [hg]; decide)
  have hz34 := slack_zero v 3 4 (by decide) (by rw [hg]; decide)
  repeat' constructor
  all_goals linarith only [h0,h1,h2,h3,h4,ht,hx0,hx1,hx2,hx3,hx4,hz04,hz13,hz23,hz24,hz34]

/-- A single actual normalized stress on the canonical graph. This is
an existence theorem; universal vanishing still needs the Lemma 11 test. -/
theorem actual_graph_stress (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val) :
    ∃ l e : I → ℝ, NoTriple l ∧ (∑ i, l i)=0 ∧
      C53StressInputs.coordMatrix v.val *ᵥ l=0 ∧
      (∀ i j, i≠j → 0≤e i+e j-l i*l j) ∧
      (∀ i j, actualGraph v i j=true → e i+e j=l i*l j) := by
  obtain ⟨_,l,hker,hl,hn,hkl,hno⟩ := kernel_at_maximum v hm
  obtain ⟨e,he,he0⟩ := normalized_pair_stress v l hm
    (C53FeasibleFamily.positive_at_maximum v.val hm) hker hl hn hkl
  refine ⟨l,e,hno,hl,hkl,he,?_⟩
  intro i j hij
  obtain ⟨hne,hi⟩ := (edge_iff v i j).1 hij
  exact he0 i j hne hi

/-- The five nonnegative products in the opening of Lemma 13, obtained
from genuine stress data at an actual global maximum. -/
theorem path_products (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=path) :
    ∃ l : I → ℝ, NoTriple l ∧ (∑ i, l i)=0 ∧
      C53StressInputs.coordMatrix v.val *ᵥ l=0 ∧
      0≤(l 0-l 2)*(l 1-l 3) ∧ 0≤(l 2-l 4)*(l 1-l 3) ∧
      0≤(l 1-l 2)*(l 0-l 3) ∧ 0≤(l 1-l 4)*(l 2-l 3) ∧
      0≤(l 0-l 3)*(l 1-l 4) := by
  obtain ⟨l,e,hno,hl,hker,hw,hz⟩ := actual_graph_stress v hm
  have h01 := hz 0 1 (by rw [hg]; decide)
  have h12 := hz 1 2 (by rw [hg]; decide)
  have h23 := hz 2 3 (by rw [hg]; decide)
  have h34 := hz 3 4 (by rw [hg]; decide)
  have h03 := hw 0 3 (by decide)
  have h14 := hw 1 4 (by decide)
  have h02 := hw 0 2 (by decide)
  have h13 := hw 1 3 (by decide)
  have h24 := hw 2 4 (by decide)
  have h04 := hw 0 4 (by decide)
  refine ⟨l,hno,hl,hker,?_,?_,?_,?_,?_⟩ <;>
    nlinarith only [h01,h12,h23,h34,h03,h14,h02,h13,h24,h04]

/-- Affine change of stress coordinates in the triangle arguments.
No singleton equations are asserted here. -/
theorem affine_pair_stress (l e : I → ℝ) (s t : ℝ) (G : Graph)
    (hno : NoTriple l) (hs : s≠0)
    (h : ∀ i j, i≠j → 0≤e i+e j-l i*l j)
    (hz : ∀ i j, G i j=true → e i+e j=l i*l j) :
    let y := fun i => s*(l i-t)
    let H := fun i => s^2*(e i-t*l i+t^2/2)
    NoTriple y ∧ (∀ i j, i≠j → 0≤H i+H j-y i*y j) ∧
      (∀ i j, G i j=true → H i+H j=y i*y j) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i j k hij hjk hik hh
    have h1 : l i=l j := by
      have he : s*(l i-l j)=0 := by nlinarith only [hh.1]
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hs)
    have h2 : l j=l k := by
      have he : s*(l j-l k)=0 := by nlinarith only [hh.2]
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hs)
    exact hno i j k hij hjk hik ⟨h1,h2⟩
  · intro i j hij
    have he : s^2*(e i-t*l i+t^2/2)+s^2*(e j-t*l j+t^2/2)-s*(l i-t)*(s*(l j-t))=
        s^2*(e i+e j-l i*l j) := by ring
    rw [he]
    exact mul_nonneg (sq_nonneg s) (h i j hij)
  · intro i j hij
    have he := hz i j hij
    calc
      s^2*(e i-t*l i+t^2/2)+s^2*(e j-t*l j+t^2/2) = s^2*(e i+e j-t*l i-t*l j+t^2) := by ring
      _ = s*(l i-t)*(s*(l j-t)) := by rw [he]; ring

/-- The tail graph's normalized affine stress gives the strict signs
used in its sphere-variation proof. The normalization y=(0,p,1,u,v)
and |p|≤1 is the symmetry/scale choice in the paper. -/
theorem tail_affine_signs (p u v : ℝ) (H : I → ℝ)
    (hno : NoTriple (![0,p,1,u,v] : I → ℝ)) (hp : p≤1)
    (h : ∀ i j : I, i≠j → 0≤H i+H j-(![0,p,1,u,v] : I → ℝ) i*(![0,p,1,u,v] : I → ℝ) j)
    (hz : ∀ i j : I, tail i j=true → H i+H j=(![0,p,1,u,v] : I → ℝ) i*(![0,p,1,u,v] : I → ℝ) j) :
    0≤p ∧ u<0 ∧ v<0 := by
  have h01 := hz 0 1 (by decide)
  have h02 := hz 0 2 (by decide)
  have h12 := hz 1 2 (by decide)
  have h03 := hz 0 3 (by decide)
  have h34 := hz 3 4 (by decide)
  have h13 := h 1 3 (by decide)
  have h23 := h 2 3 (by decide)
  have h24 := h 2 4 (by decide)
  have h04 := h 0 4 (by decide)
  norm_num at h01 h02 h12 h03 h34 h13 h23 h24 h04
  apply C53GraphGeometry.tail_kernel_signs p u v hp
  · nlinarith only [h01,h02,h12,h03,h34,h13]
  · nlinarith only [h01,h02,h12,h03,h34,h23]
  · nlinarith only [h01,h02,h12,h03,h34,h24]
  · nlinarith only [h01,h02,h12,h03,h34,h04]
  · rintro ⟨h1,h2⟩
    apply hno 1 2 3 (by decide) (by decide) (by decide)
    simp [h1,h2]
  · rintro ⟨h1,h2⟩
    apply hno 0 1 3 (by decide) (by decide) (by decide)
    simp [h1,h2]
  · rintro ⟨h1,h2⟩
    apply hno 0 1 4 (by decide) (by decide) (by decide)
    simp [h1,h2]

/-- The five bull multiplier inequalities before normalization, directly
from its affine stress equations. -/
theorem bull_affine_products (P Q U V : ℝ) (H : I → ℝ)
    (h : ∀ i j : I, i≠j → 0≤H i+H j-(![0,P,Q,U,V] : I → ℝ) i*(![0,P,Q,U,V] : I → ℝ) j)
    (hz : ∀ i j : I, bull i j=true → H i+H j=(![0,P,Q,U,V] : I → ℝ) i*(![0,P,Q,U,V] : I → ℝ) j) :
    0≤P*(V-Q) ∧ 0≤P*(Q-U) ∧ 0≤Q*(P-U) ∧ 0≤V*(P-Q) ∧ 0≤V*(P-U) := by
  have h01 := hz 0 1 (by decide)
  have h02 := hz 0 2 (by decide)
  have h12 := hz 1 2 (by decide)
  have h03 := hz 0 3 (by decide)
  have h14 := hz 1 4 (by decide)
  have h04 := h 0 4 (by decide)
  have h13 := h 1 3 (by decide)
  have h23 := h 2 3 (by decide)
  have h24 := h 2 4 (by decide)
  have h34 := h 3 4 (by decide)
  norm_num at h01 h02 h12 h03 h14 h04 h13 h23 h24 h34
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    nlinarith only [h01,h02,h12,h03,h14,h04,h13,h23,h24,h34]

#print axioms path_slack
#print axioms fork_slack
#print axioms leaves_slack
#print axioms tail_slack
#print axioms bull_slack
#print axioms path_products
#print axioms tail_affine_signs
#print axioms bull_affine_products
end C53ExactGraphInputs
