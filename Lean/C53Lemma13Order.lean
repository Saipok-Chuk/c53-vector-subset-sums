import C53PathOrder
import C53SingletonStress
import Mathlib.Tactic.LinearCombination

/-! Paper Lemma 13 (p5.tex), first paragraph: kernel order and singleton
layers. The strict cycle products and actual singleton stress are taken
from the verified baseline. The same centered kernel line is used for
both. No moving-circle second-order assertion is made in this module. -/
open scoped BigOperators Matrix
noncomputable section
namespace C53Lemma13Order
open C53Reduction C53Existence C53KKT
open C53RankBridge C53StressInputs C53ForbiddenGraphs C53KernelClosure C53GraphLift
abbrev Z := ZeroSum E3
set_option maxHeartbeats 8000000

private theorem sum5 {A : Type*} [AddCommMonoid A] (f : I → A) :
    (∑ i, f i)=f 0+(f 1+(f 2+(f 3+f 4))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;> rfl

/-- All six reciprocal/weight identities in the first paragraph of P5.
The proof uses exactly the four inactive-edge equations and the centered
kernel equation. -/
theorem path_reciprocals (l η φ : I → ℝ) (τ : ℝ)
    (hl : ∑ i, l i=0)
    (h01 : η 0+η 1=τ*l 0*l 1) (h12 : η 1+η 2=τ*l 1*l 2)
    (h23 : η 2+η 3=τ*l 2*l 3) (h34 : η 3+η 4=τ*l 3*l 4)
    (hφ : ∀ i, φ i=η i+(∑ j,η j)+2*τ*(l i)^2) :
    φ 1=τ*((l 1-l 3)*(l 1-l 4)) ∧
    φ 3=τ*((l 3-l 0)*(l 3-l 1)) ∧
    φ 0-φ 2=τ*((l 0-l 3)*(l 0-l 4)-(l 2-l 3)*(l 2-l 4)) ∧
    φ 4-φ 2=τ*((l 4-l 0)*(l 4-l 1)-(l 2-l 0)*(l 2-l 1)) ∧
    η 0+η 2-τ*l 0*l 2=φ 2-τ*((l 2-l 3)*(l 2-l 4)) ∧
    η 2+η 4-τ*l 2*l 4=φ 2-τ*((l 2-l 0)*(l 2-l 1)) := by
  simp only [sum5] at hl hφ
  have f0 := hφ 0
  have f1 := hφ 1
  have f2 := hφ 2
  have f3 := hφ 3
  have f4 := hφ 4
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination h01+h12+h34+f1+(τ*l 1)*hl
  · linear_combination h01+h23+h34+f3+(τ*l 3)*hl
  · linear_combination h01-h12+f0-f2+(τ*(l 0-l 2))*hl
  · linear_combination -h23+h34-f2+f4+(τ*(l 4-l 2))*hl
  · linear_combination -h12-h34-f2-(τ*l 2)*hl
  · linear_combination -h01-h23-f2-(τ*l 2)*hl

private theorem square_lt_imp_lt {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (h : a^2<b^2) : a<b := by
  by_contra! hn
  have he := mul_nonneg (sub_nonneg.mpr hn) (add_nonneg ha hb)
  nlinarith only [he,h]

/-- Transfer the five strict products to the actual stress vector and
orient it without changing the stress equations. In particular no
independent kernel vector is silently substituted into (S). -/
theorem oriented_stress (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=path) :
    ∃ l η σ : I → ℝ, ∃ τ : ℝ,
      0<τ ∧ (∑ i,l i)=0 ∧ coordMatrix v.val *ᵥ l=0 ∧
      (∀ i, 0≤σ i) ∧ (∀ i, ‖v.val i‖<1 → σ i=0) ∧
      (∀ i j, i≠j → 0≤η i+η j-τ*l i*l j) ∧
      (∀ i j, actualGraph v i j=true → η i+η j=τ*l i*l j) ∧
      (∀ i, 1/‖v.val i‖=σ i+η i+(∑ j,η j)+2*τ*(l i)^2) ∧
      l 2<l 0 ∧ l 4<l 2 ∧ l 3<l 0 ∧ l 2<l 1 ∧ l 4<l 1 ∧ l 3<l 2 ∧ l 3<l 1 := by
  obtain ⟨_,k,hker,hk,_,_,_⟩ := kernel_at_maximum v hm
  obtain ⟨l,η,σ,τ,hτ,hno,hl,hkl,hσ,hstrict,hpair,hzero,hrec⟩ :=
    C53SingletonStress.actual_singleton_stress v hm
  obtain ⟨z,_,hz,hkz,p1,p2,p3,p4,p5⟩ := C53PathOrder.strict_products v hm hg
  obtain ⟨b,hb⟩ := centered_kernel_line (coordMatrix v.val) k l hker hk hkl hl
  obtain ⟨d,hd⟩ := centered_kernel_line (coordMatrix v.val) k z hker hk hkz hz
  have hb0 : b≠0 := by
    intro he
    have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    rw [he,zero_mul] at h0 h1 h2
    exact hno 0 1 2 (by decide) (by decide) (by decide) ⟨h0.trans h1.symm,h1.trans h2.symm⟩
  have transfer (i j a c : I) (hp : 0<(z i-z j)*(z a-z c)) :
      0<(l i-l j)*(l a-l c) := by
    have hzprod : (z i-z j)*(z a-z c)=d^2*((k i-k j)*(k a-k c)) := by
      rw [hd i,hd j,hd a,hd c]
      ring
    have hlprod : (l i-l j)*(l a-l c)=b^2*((k i-k j)*(k a-k c)) := by
      rw [hb i,hb j,hb a,hb c]
      ring
    have hpos : 0<(k i-k j)*(k a-k c) := by
      by_contra! hn
      have he := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hn
      linarith only [hzprod,hp,he]
    rw [hlprod]
    exact mul_pos (sq_pos_of_ne_zero hb0) hpos
  have t1 := transfer 0 2 1 3 p1
  have t2 := transfer 2 4 1 3 p2
  have t3 := transfer 1 2 0 3 p3
  have t4 := transfer 1 4 2 3 p4
  have t5 := transfer 0 3 1 4 p5
  have hne : l 1≠l 3 := by
    intro he
    rw [he,sub_self,mul_zero] at t1
    exact (lt_irrefl 0) t1
  let ε : ℝ := if l 3<l 1 then 1 else -1
  let L : I → ℝ := fun i => ε*l i
  have heps : ε^2=1 := by
    by_cases h : l 3<l 1 <;> norm_num [ε,h]
  have hor : L 3<L 1 := by
    by_cases h : l 3<l 1
    · simpa [L,ε,h] using h
    · have hh : l 1<l 3 := lt_of_le_of_ne (le_of_not_gt h) hne
      simpa [L,ε,h] using hh
  have hpL (i j a c : I) : (L i-L j)*(L a-L c)=(l i-l j)*(l a-l c) := by
    calc
      _ = ε^2*((l i-l j)*(l a-l c)) := by dsimp [L]; ring
      _ = _ := by rw [heps,one_mul]
  have hpairL (i j : I) : τ*L i*L j=τ*l i*l j := by
    calc
      _ = ε^2*(τ*l i*l j) := by dsimp [L]; ring
      _ = _ := by rw [heps,one_mul]
  have hsqL (i : I) : (L i)^2=(l i)^2 := by
    calc
      _ = ε^2*(l i)^2 := by dsimp [L]; ring
      _ = _ := by rw [heps,one_mul]
  have hLs : ∑ i,L i=0 := by
    change (∑ i,ε*l i)=0
    rw [← Finset.mul_sum,hl,mul_zero]
  have hLk : coordMatrix v.val *ᵥ L=0 := by
    funext j
    have hj := congrFun hkl j
    change (∑ i,coordMatrix v.val j i*l i)=0 at hj
    change (∑ i,coordMatrix v.val j i*(ε*l i))=0
    calc
      _ = ∑ i,ε*(coordMatrix v.val j i*l i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [← Finset.mul_sum,hj,mul_zero]
  obtain ⟨o02,o24,o03,o12,o14,o32⟩ := C53PathOrder.order_of_products L hor
    (by rw [hpL]; exact t1) (by rw [hpL]; exact t2) (by rw [hpL]; exact t3)
    (by rw [hpL]; exact t4) (by rw [hpL]; exact t5)
  refine ⟨L,η,σ,τ,hτ,hLs,hLk,hσ,hstrict,?_,?_,?_,o02,o24,o03,o12,o14,o32,hor⟩
  · intro i j hij
    rw [hpairL]
    exact hpair i j hij
  · intro i j hij
    rw [hpairL]
    exact hzero i j hij
  · intro i
    rw [hsqL]
    exact hrec i

/-- Data for the next (feasible-circle) paragraph. Every field follows
from the labeled actual graph and maximality, not an additional hypothesis. -/
structure OrderedPath (v : Z) where
  l : I → ℝ
  η : I → ℝ
  σ : I → ℝ
  τ : ℝ
  tau_pos : 0<τ
  centered : (∑ i,l i)=0
  kernel : coordMatrix v.val *ᵥ l=0
  sigma_nonneg : ∀ i, 0≤σ i
  sigma_strict : ∀ i, ‖v.val i‖<1 → σ i=0
  pair_nonneg : ∀ i j, i≠j → 0≤η i+η j-τ*l i*l j
  inactive_eq : ∀ i j, actualGraph v i j=true → η i+η j=τ*l i*l j
  reciprocal : ∀ i, 1/‖v.val i‖=σ i+η i+(∑ j,η j)+2*τ*(l i)^2
  order10 : l 0<l 1
  order02 : l 2<l 0
  order24 : l 4<l 2
  order43 : l 3<l 4
  strict0 : ‖v.val 0‖<1
  strict1 : ‖v.val 1‖<1
  strict3 : ‖v.val 3‖<1
  strict4 : ‖v.val 4‖<1
  sigma0 : σ 0=0
  sigma1 : σ 1=0
  sigma3 : σ 3=0
  sigma4 : σ 4=0
  length10 : ‖v.val 1‖<‖v.val 0‖
  length34 : ‖v.val 3‖<‖v.val 4‖
  strict_center_left : ‖v.val 2‖<1 → ‖v.val 0‖<‖v.val 2‖
  strict_center_right : ‖v.val 2‖<1 → ‖v.val 4‖<‖v.val 2‖

/-- End of the original proof's first paragraph: singleton layers and
λ₁ > λ₀ > λ₂ > λ₄ > λ₃. -/
theorem actual_ordered_path (v : Z) (hm : C53.maximizes lengthSum zeroBody v.val)
    (hg : actualGraph v=path) : Nonempty (OrderedPath v) := by
  obtain ⟨l,η,σ,τ,hτ,hl,hkl,hσ,hstrict,hpair,hzero,hrec,o02,o24,o03,o12,o14,o32,o13⟩ :=
    oriented_stress v hm hg
  let a : I → ℝ := fun i => ‖v.val i‖
  let φ : I → ℝ := fun i => 1/a i-σ i
  have hp (i : I) : 0<a i := C53FeasibleFamily.positive_at_maximum v.val hm i
  have hu (i : I) : a i≤1 := hm.1.2.1 i
  have hφ (i : I) : φ i=η i+(∑ j,η j)+2*τ*(l i)^2 := by
    dsimp [φ,a]
    linarith only [hrec i]
  obtain ⟨f1,f3,d0,d4,w02,w24⟩ := path_reciprocals l η φ τ hl
    (hzero 0 1 (by rw [hg]; decide)) (hzero 1 2 (by rw [hg]; decide))
    (hzero 2 3 (by rw [hg]; decide)) (hzero 3 4 (by rw [hg]; decide)) hφ
  have hd0 : φ 2<φ 0 := by
    have hpos : 0<(l 0-l 2)*(l 0+l 2-l 3-l 4) :=
      mul_pos (sub_pos.mpr o02) (by linarith only [o03,o24])
    have he : φ 0-φ 2=τ*((l 0-l 2)*(l 0+l 2-l 3-l 4)) := by
      calc
        _ = τ*((l 0-l 3)*(l 0-l 4)-(l 2-l 3)*(l 2-l 4)) := d0
        _ = _ := by ring
    linarith only [he,mul_pos hτ hpos]
  have hd4 : φ 2<φ 4 := by
    have hpos : 0<(l 2-l 4)*(l 0+l 1-l 2-l 4) :=
      mul_pos (sub_pos.mpr o24) (by linarith only [o02,o14])
    have he : φ 4-φ 2=τ*((l 2-l 4)*(l 0+l 1-l 2-l 4)) := by
      calc
        _ = τ*((l 4-l 0)*(l 4-l 1)-(l 2-l 0)*(l 2-l 1)) := d4
        _ = _ := by ring
    linarith only [he,mul_pos hτ hpos]
  obtain ⟨hs13,hs024,hs01,hs43⟩ := C53ExactGraphInputs.path_slack v hm hg
  have hT := strict_slack_at_maximum v hm
  have he12 := C53ExactGraphInputs.slack_positive v hm.1 1 2 (by rw [hg]; decide)
  have he23 := C53ExactGraphInputs.slack_positive v hm.1 2 3 (by rw [hg]; decide)
  change (a 1)^2+(a 3)^2=(4-C53Slack.T v.val)/3 at hs13
  change (a 0)^2+(a 2)^2+(a 4)^2=2 at hs024
  change (a 0)^2-(a 1)^2=C53Slack.delta v.val 1 2 at hs01
  change (a 4)^2-(a 3)^2=C53Slack.delta v.val 2 3 at hs43
  have a1 : a 1<1 := square_lt_imp_lt (hp 1).le (by norm_num) (by nlinarith only [hs13,hT,sq_nonneg (a 3)])
  have a3 : a 3<1 := square_lt_imp_lt (hp 3).le (by norm_num) (by nlinarith only [hs13,hT,sq_nonneg (a 1)])
  have a10 : a 1<a 0 := square_lt_imp_lt (hp 1).le (hp 0).le (by linarith only [hs01,he12])
  have a34 : a 3<a 4 := square_lt_imp_lt (hp 3).le (hp 4).le (by linarith only [hs43,he23])
  have hstrict_end (i : I) (hdi : φ 2<φ i) (hc : a 2<1) : a i<1 := by
    have hφ2 : 1<φ 2 := by
      have he : 1/1<1/a 2 := (div_lt_div_iff₀ (by norm_num : (0:ℝ)<1) (hp 2)).2 (by linarith only [hc])
      dsimp [φ]
      rw [hstrict 2 hc,sub_zero]
      simpa only [div_one] using he
    by_contra! hn
    have he : a i=1 := le_antisymm (hu i) hn
    have hφi : φ i≤1 := by
      dsimp [φ]
      rw [he]
      norm_num <;> linarith only [hσ i]
    linarith only [hφ2,hdi,hφi]
  have ha04 : a 0<1 ∧ a 4<1 := by
    by_cases hc : a 2<1
    · exact ⟨hstrict_end 0 hd0 hc,hstrict_end 4 hd4 hc⟩
    · have hc1 : a 2=1 := le_antisymm (hu 2) (le_of_not_gt hc)
      rw [hc1] at hs024
      have h0p : 0<(a 0)^2 := pow_pos (hp 0) 2
      have h4p : 0<(a 4)^2 := pow_pos (hp 4) 2
      exact ⟨square_lt_imp_lt (hp 0).le (by norm_num) (by nlinarith only [hs024,h4p]),
             square_lt_imp_lt (hp 4).le (by norm_num) (by nlinarith only [hs024,h0p])⟩
  have a0 := ha04.1
  have a4 := ha04.2
  have z0 := hstrict 0 a0
  have z1 := hstrict 1 a1
  have z3 := hstrict 3 a3
  have z4 := hstrict 4 a4
  have hφ10 : φ 0<φ 1 := by
    dsimp [φ]
    simp only [z0,z1,sub_zero]
    exact (div_lt_div_iff₀ (hp 0) (hp 1)).2 (by linarith only [a10])
  have hφ34 : φ 4<φ 3 := by
    dsimp [φ]
    simp only [z4,z3,sub_zero]
    exact (div_lt_div_iff₀ (hp 4) (hp 3)).2 (by linarith only [a34])
  have hφ0 : τ*((l 0-l 3)*(l 0-l 4))≤φ 0 := by
    nlinarith only [d0,w02,hpair 0 2 (by decide)]
  have hφ4 : τ*((l 4-l 0)*(l 4-l 1))≤φ 4 := by
    nlinarith only [d4,w24,hpair 2 4 (by decide)]
  have o10 : l 0<l 1 := by
    by_contra! hn
    have he := mul_nonneg (sub_nonneg.mpr hn)
      (show 0≤l 0+l 1-l 3-l 4 by linarith only [o03,o14])
    have hpoly : 0≤(l 0-l 3)*(l 0-l 4)-(l 1-l 3)*(l 1-l 4) := by
      nlinarith only [he]
    have hmul := mul_nonneg hτ.le hpoly
    nlinarith only [hmul,hφ0,hφ10,f1]
  have o43 : l 3<l 4 := by
    by_contra! hn
    have he := mul_nonneg (sub_nonneg.mpr hn)
      (show 0≤l 0+l 1-l 3-l 4 by linarith only [o03,o14])
    have hpoly : 0≤(l 4-l 0)*(l 4-l 1)-(l 3-l 0)*(l 3-l 1) := by
      nlinarith only [he]
    have hmul := mul_nonneg hτ.le hpoly
    nlinarith only [hmul,hφ4,hφ34,f3]
  have hcend (i : I) (hdi : φ 2<φ i) (zi : σ i=0) (hc : a 2<1) : a i<a 2 := by
    dsimp [φ] at hdi
    simp only [hstrict 2 hc,zi,sub_zero] at hdi
    have he := (div_lt_div_iff₀ (hp 2) (hp i)).1 hdi
    linarith only [he]
  refine ⟨?_⟩
  exact
    { l := l
      η := η
      σ := σ
      τ := τ
      tau_pos := hτ
      centered := hl
      kernel := hkl
      sigma_nonneg := hσ
      sigma_strict := hstrict
      pair_nonneg := hpair
      inactive_eq := hzero
      reciprocal := hrec
      order10 := o10
      order02 := o02
      order24 := o24
      order43 := o43
      strict0 := a0
      strict1 := a1
      strict3 := a3
      strict4 := a4
      sigma0 := z0
      sigma1 := z1
      sigma3 := z3
      sigma4 := z4
      length10 := a10
      length34 := a34
      strict_center_left := hcend 0 hd0 z0
      strict_center_right := hcend 4 hd4 z4 }

#print axioms path_reciprocals
#print axioms oriented_stress
#print axioms actual_ordered_path
end C53Lemma13Order
