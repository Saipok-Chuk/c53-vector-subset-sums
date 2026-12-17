import C53Existence
import C53Scalar
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset

/-! The exact desired final statement, not a theorem. This module supplies
an explicit target for further proofs; it introduces no assumption. -/
noncomputable section
namespace C53Target
open C53Reduction C53Existence

/-- The actual coordinate family in equation (2) of the paper. -/
def U (r : ℝ) : Tuple E3 :=
  ![!₂[r*Real.sqrt (1-r)/(2*Real.sqrt (3+r)), Real.sqrt (3*r/(3+r)), -r/2],
    !₂[r*Real.sqrt (1-r)/(2*Real.sqrt (3+r)), -Real.sqrt (3*r/(3+r)), -r/2],
    !₂[(3-r)*Real.sqrt (1-r)/(2*Real.sqrt (3+r)), 0, -(1-r)/2],
    !₂[0,0,1],
    !₂[-Real.sqrt (1-r)*Real.sqrt (3+r)/2,0,-(1-r)/2]]

def P (v : Tuple E3) : ℝ :=
  (Finset.univ : Finset (Finset (Fin 5))).sup' Finset.univ_nonempty
    (fun s => ‖subsetSum v s‖)

def normalizedMinimizer (v : Tuple E3) : Prop :=
  lengthSum v = 1 ∧ ∀ w : Tuple E3, lengthSum w = 1 → P v ≤ P w

def exactValue (c : ℝ) : Prop :=
  (∃ v : Tuple E3, lengthSum v = 1 ∧ P v = c) ∧
  ∀ v : Tuple E3, lengthSum v = 1 → c ≤ P v

/-- Specification of the desired sharp value and complete equality orbit.
This is deliberately a proposition definition, not a proved declaration. -/
def FullSharpSpec : Prop :=
  ∃ r : ℝ, 2/5 < r ∧ r < 1/2 ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 → C53Scalar.psi s ≤ C53Scalar.psi r) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 → C53Scalar.psi s = C53Scalar.psi r → s = r) ∧
    exactValue (1 / C53Scalar.psi r) ∧
    ∀ v : Tuple E3, normalizedMinimizer v ↔
      ∃ Q : E3 ≃ₗᵢ[ℝ] E3, ∃ π : Equiv.Perm (Fin 5),
        ∀ i, v i = (1 / C53Scalar.psi r) • Q (U r (π i))

end C53Target
