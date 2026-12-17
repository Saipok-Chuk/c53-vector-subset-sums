import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The strict affine theorem of alternatives used twice in Lemma 10.
The domain is an arbitrary real vector space (in the paper it is the
zero-sum tangent space). The separating functional is supplied by
Mathlib's Hahn–Banach separation theorem, not by an extra axiom. -/
open scoped BigOperators Topology
open Filter
namespace C53Alternatives

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup E] [Module ℝ E]

/-- A finite strict affine system without a solution admits nonnegative
annihilating weights, not all zero. -/
theorem strict_affine_alternative (L : E →ₗ[ℝ] (ι → ℝ)) (b : ι → ℝ)
    (h : ¬ ∃ x : E, ∀ i, 0 < b i + L x i) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧
      (∀ x : E, ∑ i, w i * L x i = 0) ∧ ∑ i, w i * b i ≤ 0 := by
  let S : Set (ι → ℝ) := {x | ∀ i, 0 < x i}
  let T : Set (ι → ℝ) := Set.range (fun x : E => b + L x)
  have hs : Convex ℝ S := by
    intro x hx y hy a c ha hc hac i
    change 0 < a*x i+c*y i
    have hx' : 0 < x i := hx i
    have hy' : 0 < y i := hy i
    rcases lt_or_eq_of_le ha with ha'|ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx') (mul_nonneg hc hy'.le)
    · have hc' : 0 < c := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx'.le) (mul_pos hc' hy')
  have ho : IsOpen S := by
    have he : S = ⋂ i : ι, {x : ι → ℝ | 0 < x i} := by
      ext x; simp [S]
    rw [he]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  have ht : Convex ℝ T := by
    intro x hx y hy a c ha hc hac
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    refine ⟨a • u+c • v, ?_⟩
    funext i
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    calc
      b i + (a * L u i + c * L v i) = (a+c)*b i+a*L u i+c*L v i := by rw [hac]; ring
      _ = a*(b i+L u i)+c*(b i+L v i) := by ring
  have hd : Disjoint S T := by
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨u,rfl⟩ := hy
    exact h ⟨u,fun i => hx i⟩
  obtain ⟨f,k,hf,hg⟩ := geometric_hahn_banach_open hs ho ht hd
  have hfb : k ≤ f b := hg b ⟨0,by simp⟩
  let one : ι → ℝ := fun _ => 1
  have hone : one ∈ S := by intro i; norm_num [one]
  have hfone := hf one hone
  have hann : ∀ x : E, f (L x) = 0 := by
    intro x
    by_contra hn
    let a := (k-f b-1)/f (L x)
    have hh := hg (b+L (a • x)) ⟨a • x,rfl⟩
    simp only [map_add,map_smul,smul_eq_mul] at hh
    have he : a*f (L x)=k-f b-1 := div_mul_cancel₀ _ hn
    linarith
  have hbasis : ∀ i, f (Pi.single i (1:ℝ)) ≤ 0 := by
    intro i
    by_contra! hp
    let a := (k-f one+1)/f (Pi.single i (1:ℝ))
    have ha : 0 ≤ a := div_nonneg (by linarith) hp.le
    have hmem : one+a • Pi.single i (1:ℝ) ∈ S := by
      intro j
      change 0 < 1+a*(Pi.single i (1:ℝ) : ι → ℝ) j
      by_cases hj : i=j
      · subst j; simpa using (show 0 < 1+a by linarith)
      · simp [Pi.single_apply, hj, Ne.symm hj]
    have hh := hf _ hmem
    simp only [map_add,map_smul,smul_eq_mul] at hh
    have he : a*f (Pi.single i (1:ℝ))=k-f one+1 := div_mul_cancel₀ _ (ne_of_gt hp)
    linarith
  have hexp : ∀ x : ι → ℝ, f x = ∑ i, x i*f (Pi.single i (1:ℝ)) := by
    intro x
    have hx : x = ∑ i, x i • Pi.single i (1:ℝ) := by
      funext j
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
    conv_lhs => rw [hx]
    simp only [map_sum,map_smul,smul_eq_mul]
  have hk : 0 ≤ k := by
    by_contra! hk'
    have hn : f one < 0 := lt_trans hfone hk'
    let a := k/(2*f one)
    have ha : 0 < a := div_pos_of_neg_of_neg hk' (by linarith)
    have ham : a • one ∈ S := by intro i; simpa [one] using ha
    have hh := hf _ ham
    simp only [map_smul,smul_eq_mul] at hh
    have he : a*f one = k/2 := by
      dsimp [a]; field_simp [ne_of_lt hn] <;> ring
    linarith
  let w : ι → ℝ := fun i => -f (Pi.single i (1:ℝ))
  have hw : ∀ i, 0 ≤ w i := fun i => neg_nonneg.mpr (hbasis i)
  have hpos : ∃ i, 0 < w i := by
    by_contra! hzero
    have hz : ∀ i, f (Pi.single i (1:ℝ))=0 := by
      intro i; have hi := hzero i; change -f (Pi.single i (1:ℝ)) ≤ 0 at hi
      linarith [hbasis i]
    have hh : ∀ x : ι → ℝ, f x=0 := by intro x; rw [hexp]; simp [hz]
    rw [hh one] at hfone
    rw [hh b] at hfb
    linarith
  have hwexp : ∀ x : ι → ℝ, ∑ i, w i*x i = -f x := by
    intro x
    rw [hexp, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [w]; ring
  refine ⟨w,hw,hpos,?_,?_⟩
  · intro x; rw [hwexp,hann]; norm_num
  · rw [hwexp]; linarith

/-- Normalization of the multiplier of the objective, using a direction
which strictly improves every constraint. Index j denotes the objective.
This is the constraint qualification step in Lemma 10. -/
theorem objective_weight_pos (L : E →ₗ[ℝ] (ι → ℝ)) (w : ι → ℝ)
    (j : ι) (d : E) (hw : ∀ i, 0 ≤ w i) (hne : ∃ i, 0 < w i)
    (hann : ∀ x, ∑ i, w i*L x i = 0)
    (hd : ∀ i, i ≠ j → 0 < L d i) : 0 < w j := by
  by_contra! hj
  have hj0 : w j=0 := le_antisymm hj (hw j)
  obtain ⟨i,hi⟩ := hne
  have hij : i≠j := by intro he; subst i; linarith
  have hnn : ∀ k : ι, 0 ≤ w k*L d k := by
    intro k
    by_cases hk : k=j
    · subst k; simp [hj0]
    · exact mul_nonneg (hw k) (hd k hk).le
  have hs : w i*L d i ≤ ∑ k : ι, w k*L d k :=
    Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ i)
  rw [hann] at hs
  exact (not_lt_of_ge hs) (mul_pos hi (hd i hij))

/-- The normalized affine alternative. The constant inequality is the
second-order Lagrangian inequality when b contains second derivatives. -/
theorem normalized_alternative (L : E →ₗ[ℝ] (ι → ℝ)) (b : ι → ℝ)
    (j : ι) (d : E) (hd : ∀ i, i≠j → 0 < L d i)
    (h : ¬ ∃ x : E, ∀ i, 0 < b i+L x i) :
    ∃ w : ι → ℝ, w j=1 ∧ (∀ i, 0≤w i) ∧
      (∀ x : E, ∑ i, w i*L x i=0) ∧ ∑ i, w i*b i≤0 := by
  obtain ⟨w,hw,hn,ha,hb⟩ := strict_affine_alternative L b h
  have hp := objective_weight_pos L w j d hw hn ha hd
  refine ⟨fun i => w i/w j,div_self (ne_of_gt hp),fun i => div_nonneg (hw i) hp.le,?_,?_⟩
  · intro x
    calc
      (∑ i, w i/w j*L x i) = (∑ i, w i*L x i)/w j := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i hi; ring
      _ = 0 := by rw [ha]; simp
  · calc
      (∑ i, w i/w j*b i) = (∑ i, w i*b i)/w j := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i hi; ring
      _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hb hp.le

/-- If the signed, scaled changes along actual curves converge to the
linearized quantities, and no curve can eventually improve every quantity,
then the normalized alternative applies. This is common to the first and
second order multiplier arguments. The curve limits must be proved for the
specific objective and constraints, not installed as axioms. -/
theorem multipliers_from_curve_limits {α : Type*} (F : Filter α) [F.NeBot]
    (L : E →ₗ[ℝ] (ι → ℝ)) (b : ι → ℝ) (j : ι) (d : E)
    (R : E → ι → α → ℝ)
    (hd : ∀ i, i≠j → 0 < L d i)
    (hlim : ∀ x i, Tendsto (R x i) F (𝓝 (b i+L x i)))
    (hmax : ∀ x, ∀ᶠ t in F, ¬ ∀ i, 0 < R x i t) :
    ∃ w : ι → ℝ, w j=1 ∧ (∀ i, 0≤w i) ∧
      (∀ x : E, ∑ i, w i*L x i=0) ∧ ∑ i, w i*b i≤0 := by
  apply normalized_alternative L b j d hd
  rintro ⟨x,hx⟩
  have he : ∀ᶠ t in F, ∀ i, 0 < R x i t := by
    apply Filter.eventually_all.2
    intro i
    exact (hlim x i).eventually (Ioi_mem_nhds (hx i))
  have hc : ∀ᶠ t in F, False := (he.and (hmax x)).mono (fun _ h => h.2 h.1)
  obtain ⟨_,ht⟩ := hc.exists
  exact ht

#print axioms multipliers_from_curve_limits
#print axioms strict_affine_alternative
#print axioms normalized_alternative
end C53Alternatives
