import C53Normalize
import C53Nondegenerate
import C53Calculus

/-! Theorem 2, normalization glue only. The single explicit hypothesis is
exactly the global maximal orbit which the geometric exclusions and
Theorem 1 must prove. This is NOT a proof of FullSharpSpec without inputs. -/
open scoped BigOperators
noncomputable section
namespace C53FinalBridge
open C53Reduction C53Existence C53Target C53Normalize

abbrev V := Tuple E3

def MaxOrbit (r : ℝ) : Prop := ∀ u : V,
  C53.maximizes lengthSum zeroBody u ↔
    ∃ Q : E3 ≃ₗᵢ[ℝ] E3, ∃ π : Equiv.Perm (Fin 5),
      ∀ i, u i=Q (U r (π i))

 theorem orbit_length (r : ℝ) (u : V) (Q : E3 ≃ₗᵢ[ℝ] E3) (π : Equiv.Perm (Fin 5))
    (hu : ∀ i, u i=Q (U r (π i))) (hr : 0≤r) (hr' : r≤1) :
    lengthSum u=C53Scalar.psi r := by
  have h : lengthSum u=lengthSum (C53Nondegenerate.relabel π (U r)) := by
    unfold lengthSum
    apply Finset.sum_congr rfl
    intro i _
    rw [hu,Q.norm_map]
    rfl
  rw [h,C53Nondegenerate.relabel_length,U_length r hr hr']

 theorem full_spec_of_global_orbit
    (hgeo : ∀ r : ℝ, 2/5<r → r<1/2 →
      (∀ s : ℝ, 0≤s → s≤1 → C53Scalar.psi s≤C53Scalar.psi r) → MaxOrbit r) :
    FullSharpSpec := by
  obtain ⟨r,hr,hr',hmax,huniq⟩ := C53Calculus.unique_scalar_maximum
  have h0 : 0≤r := by linarith
  have h1 : r≤1 := by linarith
  have hψ := psi_pos r
  have horb := hgeo r hr hr' hmax
  have hU : C53.maximizes lengthSum zeroBody (U r) :=
    (horb _).2 ⟨LinearIsometryEquiv.refl ℝ E3,Equiv.refl _,fun i => rfl⟩
  refine ⟨r,hr,hr',hmax,huniq,?_,?_⟩
  · simpa only [U_length r h0 h1] using exactValue_of_maximum _ hU
  · intro v
    constructor
    · intro hv
      let u := scale (1/P v) v
      have hm : C53.maximizes lengthSum zeroBody u := minimizer_to_maximum v hv
      obtain ⟨Q,π,hu⟩ := (horb u).1 hm
      have hL := orbit_length r u Q π hu h0 h1
      have hp := normalized_P_pos v hv.1
      have hL' : lengthSum u=1/P v := by
        dsimp [u]
        rw [length_scale _ _ (by positivity),hv.1,mul_one]
      have hP : P v=1/C53Scalar.psi r := by
        rw [hL'] at hL
        apply (eq_div_iff hψ.ne').2
        have h := (div_eq_iff hp.ne').1 hL
        linarith only [h]
      refine ⟨Q,π,?_⟩
      intro i
      have hi := hu i
      change (1/P v) • v i=Q (U r (π i)) at hi
      calc
        v i = P v • ((1/P v) • v i) := by rw [smul_smul,show P v*(1/P v)=1 by field_simp [hp.ne'],one_smul]
        _ = (1/C53Scalar.psi r) • Q (U r (π i)) := by rw [hi,hP]
    · rintro ⟨Q,π,hv⟩
      let u : V := fun i => Q (U r (π i))
      have hm : C53.maximizes lengthSum zeroBody u := (horb u).2 ⟨Q,π,fun i => rfl⟩
      have hL := orbit_length r u Q π (fun i => rfl) h0 h1
      have he : v=scale (1/lengthSum u) u := by
        funext i
        rw [scale_apply,hL,hv i]
      rw [he]
      exact maximum_to_minimizer u hm

#print axioms full_spec_of_global_orbit
end C53FinalBridge
