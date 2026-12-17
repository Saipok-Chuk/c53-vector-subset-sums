import C53KernelClosure
import Mathlib.Data.Fintype.Perm

/-! Paper Lemma 12, as a classification of the actual strictly inactive
pairs. In contrast to the previous mask certificate, the conclusion
contains actual permutations of Fin 5. -/
open scoped BigOperators
namespace C53GraphLift
open C53Reduction C53Existence C53RankBridge C53ForbiddenGraphs C53KernelClosure C53KKT
abbrev Graph := I → I → Bool

-- The ten off-diagonal Boolean entries; diagonal entries are always false.
def fromBits (a b c d e f g h k l : Bool) : Graph := fun i j =>
  match min i.val j.val, max i.val j.val with
  | 0,1 => a
  | 0,2 => b
  | 0,3 => c
  | 0,4 => d
  | 1,2 => e
  | 1,3 => f
  | 1,4 => g
  | 2,3 => h
  | 2,4 => k
  | 3,4 => l
  | _,_ => false

def template (es : List (Nat × Nat)) : Graph := fun i j =>
  es.contains (min i.val j.val,max i.val j.val)

def square : Graph := template [(0,1),(0,3),(1,2),(2,3)]
def bowtie : Graph := template [(0,1),(0,2),(0,3),(0,4),(1,2),(3,4)]
def cycle : Graph := template [(0,1),(1,2),(2,3),(3,4),(0,4)]
def path : Graph := template [(0,1),(1,2),(2,3),(3,4)]
def fork : Graph := template [(0,1),(1,2),(1,3),(3,4)]
def leaves : Graph := template [(0,1),(0,2),(1,2),(0,3),(0,4)]
def bull : Graph := template [(0,1),(0,2),(1,2),(0,3),(1,4)]
def tail : Graph := template [(0,1),(0,2),(1,2),(0,3),(3,4)]

abbrev HasSubgraph (G T : Graph) : Prop :=
  ∃ π : Equiv.Perm I, ∀ i j : I, T i j=true → G (π i) (π j)=true
abbrev HasExact (G T : Graph) : Prop :=
  ∃ π : Equiv.Perm I, ∀ i j : I, G (π i) (π j)=T i j
abbrev Cross (G : Graph) : Prop :=
  ∃ π : Equiv.Perm I, ∀ i j : I, i.val<2 → 2≤j.val → G (π i) (π j)=false
abbrev NoIsolated (G : Graph) : Prop := ∀ i : I, ∃ j : I, i≠j ∧ G i j=true
abbrev NoCommon (G : Graph) : Prop := ∀ i : I,
  ∃ j k : I, j≠k ∧ j≠i ∧ k≠i ∧ G j k=true
abbrev Good (G : Graph) : Prop := NoIsolated G ∧ NoCommon G ∧
  ¬HasSubgraph G square ∧ ¬HasSubgraph G bowtie ∧ ¬HasSubgraph G cycle
abbrev Covered (G : Graph) : Prop := Cross G ∨ HasExact G path ∨ HasExact G fork ∨
  HasExact G leaves ∨ HasExact G bull ∨ HasExact G tail

-- Certificate strategy: every concrete graph is assigned an explicit witness.
-- No decidability instance for an existential over Equiv.Perm is required.
-- These two lemmas handle failure of the degree conditions.
private theorem cover_of_isolated (G : Graph) (i : I)
    (h : ∀ j : I, G i j = false) (hg : Good G) : Covered G := by
  obtain ⟨j, _, hj⟩ := hg.1 i
  rw [h j] at hj
  contradiction

private theorem cover_of_common (G : Graph) (i : I)
    (h : ∀ j k : I, j ≠ i → k ≠ i → G j k = false)
    (hg : Good G) : Covered G := by
  obtain ⟨j, k, _, hj, hk, he⟩ := hg.2.1 i
  rw [h j k hj hk] at he
  contradiction

private def certPerm01234 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 3
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 3
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm01243 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 4
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 4
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm01324 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 2
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 2
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm01342 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 2
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm01423 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 2
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm01432 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 3
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 3
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm02134 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 3
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 3
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm02143 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 4
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 4
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm02314 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 1
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 3
    | 2 => 1
    | 3 => 2
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm02341 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 4
    | 2 => 1
    | 3 => 2
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm02413 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 2
    | 2 => 4
    | 3 => 1
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 3
    | 2 => 1
    | 3 => 4
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm02431 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 2
    | 2 => 4
    | 3 => 3
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 4
    | 2 => 1
    | 3 => 3
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm03124 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 3
    | 2 => 1
    | 3 => 2
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 1
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm03142 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 3
    | 2 => 1
    | 3 => 4
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 2
    | 2 => 4
    | 3 => 1
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm03214 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 3
    | 2 => 2
    | 3 => 1
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 3
    | 2 => 2
    | 3 => 1
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm03241 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 3
    | 2 => 2
    | 3 => 4
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 4
    | 2 => 2
    | 3 => 1
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm03412 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 1
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 1
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm03421 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 2
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 4
    | 2 => 3
    | 3 => 1
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm04123 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 4
    | 2 => 1
    | 3 => 2
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm04132 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 4
    | 2 => 1
    | 3 => 3
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 2
    | 2 => 4
    | 3 => 3
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm04213 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 4
    | 2 => 2
    | 3 => 1
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 3
    | 2 => 2
    | 3 => 4
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm04231 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 4
    | 2 => 2
    | 3 => 3
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 4
    | 2 => 2
    | 3 => 3
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm04312 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 4
    | 2 => 3
    | 3 => 1
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 2
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm04321 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 4
    | 2 => 3
    | 3 => 2
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 0
    | 1 => 4
    | 2 => 3
    | 3 => 2
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm10234 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 0
    | 2 => 2
    | 3 => 3
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 0
    | 2 => 2
    | 3 => 3
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm10243 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 0
    | 2 => 2
    | 3 => 4
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 0
    | 2 => 2
    | 3 => 4
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm10324 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 0
    | 2 => 3
    | 3 => 2
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 0
    | 2 => 3
    | 3 => 2
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm10342 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 0
    | 2 => 3
    | 3 => 4
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 0
    | 2 => 4
    | 3 => 2
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm10423 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 0
    | 2 => 4
    | 3 => 2
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 0
    | 2 => 3
    | 3 => 4
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm10432 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 0
    | 2 => 4
    | 3 => 3
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 0
    | 2 => 4
    | 3 => 3
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm12034 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 0
    | 3 => 3
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 0
    | 2 => 1
    | 3 => 3
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm12043 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 0
    | 3 => 4
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 0
    | 2 => 1
    | 3 => 4
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm12304 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 0
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 0
    | 2 => 1
    | 3 => 2
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm12340 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 0
    | 2 => 1
    | 3 => 2
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm12403 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 4
    | 3 => 0
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 0
    | 2 => 1
    | 3 => 4
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm12430 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 4
    | 3 => 3
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 0
    | 2 => 1
    | 3 => 3
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm13024 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 3
    | 2 => 0
    | 3 => 2
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 0
    | 2 => 3
    | 3 => 1
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm13042 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 3
    | 2 => 0
    | 3 => 4
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 0
    | 2 => 4
    | 3 => 1
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm13204 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 3
    | 2 => 2
    | 3 => 0
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 0
    | 2 => 2
    | 3 => 1
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm13240 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 3
    | 2 => 2
    | 3 => 4
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 0
    | 2 => 2
    | 3 => 1
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm13402 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 0
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 0
    | 2 => 4
    | 3 => 1
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm13420 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 2
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 0
    | 2 => 3
    | 3 => 1
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm14023 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 4
    | 2 => 0
    | 3 => 2
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 0
    | 2 => 3
    | 3 => 4
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm14032 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 4
    | 2 => 0
    | 3 => 3
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 0
    | 2 => 4
    | 3 => 3
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm14203 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 4
    | 2 => 2
    | 3 => 0
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 0
    | 2 => 2
    | 3 => 4
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm14230 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 4
    | 2 => 2
    | 3 => 3
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 0
    | 2 => 2
    | 3 => 3
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm14302 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 4
    | 2 => 3
    | 3 => 0
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 0
    | 2 => 4
    | 3 => 2
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm14320 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 4
    | 2 => 3
    | 3 => 2
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 0
    | 2 => 3
    | 3 => 2
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm20134 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 0
    | 2 => 1
    | 3 => 3
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 0
    | 3 => 3
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm20143 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 0
    | 2 => 1
    | 3 => 4
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 0
    | 3 => 4
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm20314 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 0
    | 2 => 3
    | 3 => 1
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 3
    | 2 => 0
    | 3 => 2
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm20341 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 0
    | 2 => 3
    | 3 => 4
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 4
    | 2 => 0
    | 3 => 2
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm20413 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 0
    | 2 => 4
    | 3 => 1
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 3
    | 2 => 0
    | 3 => 4
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm20431 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 0
    | 2 => 4
    | 3 => 3
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 4
    | 2 => 0
    | 3 => 3
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm21034 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 1
    | 2 => 0
    | 3 => 3
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 1
    | 2 => 0
    | 3 => 3
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm21043 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 1
    | 2 => 0
    | 3 => 4
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 1
    | 2 => 0
    | 3 => 4
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm21304 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 0
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 1
    | 2 => 0
    | 3 => 2
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm21340 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 1
    | 2 => 0
    | 3 => 2
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm21403 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 1
    | 2 => 4
    | 3 => 0
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 1
    | 2 => 0
    | 3 => 4
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm21430 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 1
    | 2 => 4
    | 3 => 3
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 1
    | 2 => 0
    | 3 => 3
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm23014 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 3
    | 2 => 0
    | 3 => 1
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 3
    | 2 => 0
    | 3 => 1
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm23041 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 3
    | 2 => 0
    | 3 => 4
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 4
    | 2 => 0
    | 3 => 1
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm23104 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 3
    | 2 => 1
    | 3 => 0
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 2
    | 2 => 0
    | 3 => 1
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm23140 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 3
    | 2 => 1
    | 3 => 4
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 2
    | 2 => 0
    | 3 => 1
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm23401 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 3
    | 2 => 4
    | 3 => 0
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 0
    | 3 => 1
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm23410 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 3
    | 2 => 4
    | 3 => 1
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 3
    | 2 => 0
    | 3 => 1
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm24013 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 4
    | 2 => 0
    | 3 => 1
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 3
    | 2 => 0
    | 3 => 4
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm24031 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 4
    | 2 => 0
    | 3 => 3
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 4
    | 2 => 0
    | 3 => 3
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm24103 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 4
    | 2 => 1
    | 3 => 0
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 2
    | 2 => 0
    | 3 => 4
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm24130 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 4
    | 2 => 1
    | 3 => 3
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 2
    | 2 => 0
    | 3 => 3
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm24301 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 4
    | 2 => 3
    | 3 => 0
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 0
    | 3 => 2
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm24310 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 4
    | 2 => 3
    | 3 => 1
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 3
    | 2 => 0
    | 3 => 2
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm30124 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 0
    | 2 => 1
    | 3 => 2
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 0
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm30142 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 0
    | 2 => 1
    | 3 => 4
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 4
    | 3 => 0
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm30214 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 0
    | 2 => 2
    | 3 => 1
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 3
    | 2 => 2
    | 3 => 0
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm30241 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 0
    | 2 => 2
    | 3 => 4
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 4
    | 2 => 2
    | 3 => 0
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm30412 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 0
    | 2 => 4
    | 3 => 1
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 0
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm30421 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 0
    | 2 => 4
    | 3 => 2
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 4
    | 2 => 3
    | 3 => 0
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm31024 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 1
    | 2 => 0
    | 3 => 2
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 0
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm31204 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 1
    | 2 => 2
    | 3 => 0
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 1
    | 2 => 2
    | 3 => 0
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm31240 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 1
    | 2 => 2
    | 3 => 4
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 1
    | 2 => 2
    | 3 => 0
    | _ => 3
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm31402 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 1
    | 2 => 4
    | 3 => 0
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 1
    | 2 => 4
    | 3 => 0
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm31420 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 1
    | 2 => 4
    | 3 => 2
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 1
    | 2 => 3
    | 3 => 0
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm32014 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 2
    | 2 => 0
    | 3 => 1
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 3
    | 2 => 1
    | 3 => 0
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm32104 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 2
    | 2 => 1
    | 3 => 0
    | _ => 4
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 2
    | 2 => 1
    | 3 => 0
    | _ => 4
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm32401 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 2
    | 2 => 4
    | 3 => 0
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 1
    | 3 => 0
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm32410 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 2
    | 2 => 4
    | 3 => 1
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 3
    | 2 => 1
    | 3 => 0
    | _ => 2
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm34012 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 0
    | 3 => 1
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 3
    | 2 => 4
    | 3 => 0
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm34021 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 0
    | 3 => 2
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 2
    | 1 => 4
    | 2 => 3
    | 3 => 0
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm34102 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 1
    | 3 => 0
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 2
    | 2 => 4
    | 3 => 0
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm34120 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 1
    | 3 => 2
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 2
    | 2 => 3
    | 3 => 0
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm34201 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 2
    | 3 => 0
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 2
    | 3 => 0
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm34210 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 2
    | 3 => 1
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 3
    | 2 => 2
    | 3 => 0
    | _ => 1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm40123 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 0
    | 2 => 1
    | 3 => 2
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | _ => 0
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm40132 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 0
    | 2 => 1
    | 3 => 3
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 2
    | 2 => 4
    | 3 => 3
    | _ => 0
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm40213 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 0
    | 2 => 2
    | 3 => 1
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 3
    | 2 => 2
    | 3 => 4
    | _ => 0
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm40231 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 0
    | 2 => 2
    | 3 => 3
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 4
    | 2 => 2
    | 3 => 3
    | _ => 0
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm40312 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 0
    | 2 => 3
    | 3 => 1
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 3
    | 2 => 4
    | 3 => 2
    | _ => 0
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm40321 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 0
    | 2 => 3
    | 3 => 2
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 4
    | 2 => 3
    | 3 => 2
    | _ => 0
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm41203 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 1
    | 2 => 2
    | 3 => 0
    | _ => 3
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 1
    | 2 => 2
    | 3 => 4
    | _ => 0
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm41230 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 1
    | 2 => 2
    | 3 => 3
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 1
    | 2 => 2
    | 3 => 3
    | _ => 0
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm41302 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 1
    | 2 => 3
    | 3 => 0
    | _ => 2
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 1
    | 2 => 4
    | 3 => 2
    | _ => 0
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm41320 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 1
    | 2 => 3
    | 3 => 2
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 1
    | 2 => 3
    | 3 => 2
    | _ => 0
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm42301 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 2
    | 2 => 3
    | 3 => 0
    | _ => 1
  invFun := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 1
    | 3 => 2
    | _ => 0
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private def certPerm42310 : Equiv.Perm I where
  toFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 2
    | 2 => 3
    | 3 => 1
    | _ => 0
  invFun := fun i =>
    match i.val with
    | 0 => 4
    | 1 => 3
    | 2 => 1
    | 3 => 2
    | _ => 0
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock00000 (f g h k l : Bool) :
    Good (fromBits false false false false false f g h k l) →
      Covered (fromBits false false false false false f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock00001 (f g h k l : Bool) :
    Good (fromBits false false false false true f g h k l) →
      Covered (fromBits false false false false true f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 0 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock00010 (f g h k l : Bool) :
    Good (fromBits false false false true false f g h k l) →
      Covered (fromBits false false false true false f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_common _ 4 (by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm23014, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm04132, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm04123, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm42301, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm13024, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm04231, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inl ⟨certPerm04123, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inl ⟨certPerm04231, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm34210, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm04213, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm41302, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact Or.inr (Or.inl ⟨certPerm04132, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm34120, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock00011 (f g h k l : Bool) :
    Good (fromBits false false false true true f g h k l) →
      Covered (fromBits false false false true true f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm12034, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm04321, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inl ⟨certPerm04123, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inl ⟨certPerm04321, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm24310, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm04312, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm41203, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact Or.inr (Or.inl ⟨certPerm04123, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm24130, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inl ⟨certPerm04123, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inl ⟨certPerm04312, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inl ⟨certPerm04213, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inl ⟨certPerm04123, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm31240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm21340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm21340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm14320, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm14230, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock00100 (f g h k l : Bool) :
    Good (fromBits false false true false false f g h k l) →
      Covered (fromBits false false true false false f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm03124, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm14230, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inl ⟨certPerm14023, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inl ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm34201, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm24013, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_common _ 3 (by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm03124, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm32401, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inl ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm34102, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm03214, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm31402, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact False.elim (hg.2.2.1 ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock00101 (f g h k l : Bool) :
    Good (fromBits false false true false true f g h k l) →
      Covered (fromBits false false true false true f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm12034, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inl ⟨certPerm03124, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inl ⟨certPerm03421, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm03421, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm23410, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inl ⟨certPerm03124, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inl ⟨certPerm03412, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inl ⟨certPerm03124, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm41230, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact Or.inr (Or.inl ⟨certPerm03214, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm21430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm03412, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inl ⟨certPerm03124, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm31204, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm23140, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm21430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm13420, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock00110 (f g h k l : Bool) :
    Good (fromBits false false true true false f g h k l) →
      Covered (fromBits false false true true false f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm14203, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm40312, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact Or.inr (Or.inl ⟨certPerm14032, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm34021, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inl ⟨certPerm13042, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm34012, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm13204, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm30412, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock00111 (f g h k l : Bool) :
    Good (fromBits false false true true true f g h k l) →
      Covered (fromBits false false true true true f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact Or.inl ⟨certPerm12034, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inl ⟨certPerm12034, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inl ⟨certPerm12403, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm40321, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact Or.inr (Or.inl ⟨certPerm12304, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm30421, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inl ⟨certPerm21403, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm40312, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm41203, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.2.1 ⟨certPerm40312, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.2.2 ⟨certPerm03214, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inl ⟨certPerm21304, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm30412, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.2.2 ⟨certPerm03124, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm31204, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.2.1 ⟨certPerm30412, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock01000 (f g h k l : Bool) :
    Good (fromBits false true false false false f g h k l) →
      Covered (fromBits false true false false false f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm14320, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inl ⟨certPerm14023, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inl ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm24301, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inl ⟨certPerm13024, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inl ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm13420, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm23401, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inl ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inl ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inl ⟨certPerm02413, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm41320, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact Or.inr (Or.inl ⟨certPerm02314, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm31420, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock01001 (f g h k l : Bool) :
    Good (fromBits false true false false true f g h k l) →
      Covered (fromBits false true false false true f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm34012, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact cover_of_common _ 2 (by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm23401, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inl ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm24103, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm02314, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm21403, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inl ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm02413, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact False.elim (hg.2.2.1 ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm23104, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm21304, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact False.elim (hg.2.2.1 ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm31420, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm13420, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock01010 (f g h k l : Bool) :
    Good (fromBits false true false true false f g h k l) →
      Covered (fromBits false true false true false f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm14302, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm40213, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact Or.inr (Or.inl ⟨certPerm14023, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm24031, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inl ⟨certPerm13024, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inl ⟨certPerm13402, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inl ⟨certPerm13024, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm40231, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact Or.inr (Or.inl ⟨certPerm13204, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm20431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inl ⟨certPerm20413, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm41302, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm40213, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.2.1 ⟨certPerm40213, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.2.2 ⟨certPerm02314, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock01011 (f g h k l : Bool) :
    Good (fromBits false true false true true f g h k l) →
      Covered (fromBits false true false true true f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inl ⟨certPerm12043, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm24013, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm12304, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm20413, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inl ⟨certPerm31204, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.2.2 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm20413, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm21304, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.2.1 ⟨certPerm20413, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock01100 (f g h k l : Bool) :
    Good (fromBits false true true false false f g h k l) →
      Covered (fromBits false true true false false f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm14023, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inl ⟨certPerm14302, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inl ⟨certPerm14203, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inl ⟨certPerm14023, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm30241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm20341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm13402, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inl ⟨certPerm13024, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm30214, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm23041, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inl ⟨certPerm20314, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm31402, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.2.2 ⟨certPerm02413, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm30214, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.2.1 ⟨certPerm30214, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock01101 (f g h k l : Bool) :
    Good (fromBits false true true false true f g h k l) →
      Covered (fromBits false true true false true f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inl ⟨certPerm12034, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm12403, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm23014, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm20314, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inl ⟨certPerm30214, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.2.2 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm21403, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm20314, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.2.1 ⟨certPerm20314, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock01110 (f g h k l : Bool) :
    Good (fromBits false true true true false f g h k l) →
      Covered (fromBits false true true true false f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 1 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm20341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm04321, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm04231, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm20431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm03421, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock01111 (f g h k l : Bool) :
    Good (fromBits false true true true true f g h k l) →
      Covered (fromBits false true true true true f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm30421, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm03421, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock10000 (f g h k l : Bool) :
    Good (fromBits true false false false false f g h k l) →
      Covered (fromBits true false false false false f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inl ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inl ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm24310, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inl ⟨certPerm23014, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inl ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inl ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm42310, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm24013, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inl ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm23410, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inl ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm32410, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm14302, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm13402, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock10001 (f g h k l : Bool) :
    Good (fromBits true false false false true f g h k l) →
      Covered (fromBits true false false false true f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm34012, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inl ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inl ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm32410, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm23410, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm14203, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm12403, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact False.elim (hg.2.2.1 ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm13204, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm12304, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_common _ 1 (by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm13402, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm12403, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact False.elim (hg.2.2.1 ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm12304, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock10010 (f g h k l : Bool) :
    Good (fromBits true false false true false f g h k l) →
      Covered (fromBits true false false true false f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm24301, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inl ⟨certPerm23014, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inl ⟨certPerm10432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inl ⟨certPerm10423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm42301, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm40123, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact Or.inl ⟨certPerm23014, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm40132, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm40123, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.2.1 ⟨certPerm40123, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inl ⟨certPerm24013, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inl ⟨certPerm23104, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.2.2 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm14032, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm10432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock10011 (f g h k l : Bool) :
    Good (fromBits true false false true true f g h k l) →
      Covered (fromBits true false false true true f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inl ⟨certPerm21043, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inl ⟨certPerm32104, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.2.2 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm14023, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm10423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm21304, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm12304, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm10423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.2.1 ⟨certPerm10423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock10100 (f g h k l : Bool) :
    Good (fromBits true false true false false f g h k l) →
      Covered (fromBits true false true false false f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm24013, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inl ⟨certPerm10342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm23401, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inl ⟨certPerm10324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm32401, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inl ⟨certPerm24103, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inl ⟨certPerm23014, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.2.2 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm24013, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm30142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm30124, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm30124, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.2.1 ⟨certPerm30124, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm10342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm13042, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm13240, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock10101 (f g h k l : Bool) :
    Good (fromBits true false true false true f g h k l) →
      Covered (fromBits true false true false true f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inl ⟨certPerm21034, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inl ⟨certPerm30124, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.2.2 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm21403, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm12403, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm13024, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm10324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm10324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.2.1 ⟨certPerm10324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock10110 (f g h k l : Bool) :
    Good (fromBits true false true true false f g h k l) →
      Covered (fromBits true false true true false f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm10342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm04312, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm10432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm03412, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm04132, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact cover_of_isolated _ 2 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock10111 (f g h k l : Bool) :
    Good (fromBits true false true true true f g h k l) →
      Covered (fromBits true false true true true f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm30412, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm03412, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock11000 (f g h k l : Bool) :
    Good (fromBits true true false false false f g h k l) →
      Covered (fromBits true true false false false f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm34012, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inl ⟨certPerm10243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inl ⟨certPerm10234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm32401, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm23401, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inl ⟨certPerm20143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inl ⟨certPerm32014, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.2.2 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inl ⟨certPerm20134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inl ⟨certPerm31024, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.2.2 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm31402, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm13402, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock11001 (f g h k l : Bool) :
    Good (fromBits true true false false true f g h k l) →
      Covered (fromBits true true false false true f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inl ⟨certPerm34012, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm20143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm20134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm20134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact False.elim (hg.2.2.2.1 ⟨certPerm20134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm10243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm12043, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12340, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm10234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm12034, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm12430, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm10234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact False.elim (hg.2.2.2.1 ⟨certPerm10234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock11010 (f g h k l : Bool) :
    Good (fromBits true true false true false f g h k l) →
      Covered (fromBits true true false true false f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm10243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm04213, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm10423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm02413, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm04123, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm20413, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm02413, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock11011 (f g h k l : Bool) :
    Good (fromBits true true false true true f g h k l) →
      Covered (fromBits true true false true true f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 3 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock11100 (f g h k l : Bool) :
    Good (fromBits true true true false false f g h k l) →
      Covered (fromBits true true true false false f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm10234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm10324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm03214, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm02314, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨certPerm20314, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm02314, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm03124, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock11101 (f g h k l : Bool) :
    Good (fromBits true true true false true f g h k l) →
      Covered (fromBits true true true false true f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩))))
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact cover_of_isolated _ 4 (by first | decide +kernel | intro j; fin_cases j <;> decide +kernel) hg
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock11110 (f g h k l : Bool) :
    Good (fromBits true true true true false f g h k l) →
      Covered (fromBits true true true true false f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact cover_of_common _ 0 (by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel) hg
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm03412, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm02413, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact False.elim (hg.2.2.1 ⟨certPerm02431, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm02314, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03241, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02341, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm03142, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01423, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01324, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coverBlock11111 (f g h k l : Bool) :
    Good (fromBits true true true true true f g h k l) →
      Covered (fromBits true true true true true f g h k l) := by
  cases f <;> cases g <;> cases h <;> cases k <;> cases l <;> intro hg
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)))
  · exact False.elim (hg.2.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02143, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01432, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm02134, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01342, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01243, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)
  · exact False.elim (hg.2.2.1 ⟨certPerm01234, by first | decide +kernel | intro i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩)

-- Finite proof with explicit permutation certificates for all 1024
-- labeled graphs. The 32 blocks each exhaust five remaining Boolean bits.
-- Each witness is checked by Lean's kernel when compiled.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_cover (a b c d e f g h k l : Bool) :
    Good (fromBits a b c d e f g h k l) → Covered (fromBits a b c d e f g h k l) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e
  · exact coverBlock00000 f g h k l
  · exact coverBlock00001 f g h k l
  · exact coverBlock00010 f g h k l
  · exact coverBlock00011 f g h k l
  · exact coverBlock00100 f g h k l
  · exact coverBlock00101 f g h k l
  · exact coverBlock00110 f g h k l
  · exact coverBlock00111 f g h k l
  · exact coverBlock01000 f g h k l
  · exact coverBlock01001 f g h k l
  · exact coverBlock01010 f g h k l
  · exact coverBlock01011 f g h k l
  · exact coverBlock01100 f g h k l
  · exact coverBlock01101 f g h k l
  · exact coverBlock01110 f g h k l
  · exact coverBlock01111 f g h k l
  · exact coverBlock10000 f g h k l
  · exact coverBlock10001 f g h k l
  · exact coverBlock10010 f g h k l
  · exact coverBlock10011 f g h k l
  · exact coverBlock10100 f g h k l
  · exact coverBlock10101 f g h k l
  · exact coverBlock10110 f g h k l
  · exact coverBlock10111 f g h k l
  · exact coverBlock11000 f g h k l
  · exact coverBlock11001 f g h k l
  · exact coverBlock11010 f g h k l
  · exact coverBlock11011 f g h k l
  · exact coverBlock11100 f g h k l
  · exact coverBlock11101 f g h k l
  · exact coverBlock11110 f g h k l
  · exact coverBlock11111 f g h k l

noncomputable section

/-- On K, nonunit squared pair norm is equivalent to strict positive
slack. Keeping the nonunit formulation matches the stress lemmas. -/
noncomputable def actualGraph (v : ZeroSum E3) : Graph := by
  classical
  exact fun i j => if i≠j ∧ inactive v i j then true else false

theorem edge_iff (v : ZeroSum E3) (i j : I) : actualGraph v i j=true ↔ i≠j ∧ inactive v i j := by
  classical
  simp [actualGraph]

private theorem actualGraph_symm (v : ZeroSum E3) (i j : I) :
    actualGraph v i j = actualGraph v j i := by
  classical
  have h : (i ≠ j ∧ inactive v i j) ↔ (j ≠ i ∧ inactive v j i) := by
    constructor
    · rintro ⟨hn, ha⟩
      refine ⟨Ne.symm hn, ?_⟩
      unfold inactive at ha ⊢
      rwa [add_comm (v.val j) (v.val i)]
    · rintro ⟨hn, ha⟩
      refine ⟨Ne.symm hn, ?_⟩
      unfold inactive at ha ⊢
      rwa [add_comm (v.val i) (v.val j)]
  by_cases hi : i ≠ j ∧ inactive v i j
  · have hj := h.mp hi
    simp only [actualGraph, if_pos hi, if_pos hj]
  · have hj : ¬ (j ≠ i ∧ inactive v j i) := fun hj => hi (h.mpr hj)
    simp only [actualGraph, if_neg hi, if_neg hj]

theorem actual_bits (v : ZeroSum E3) : actualGraph v =
    fromBits (actualGraph v 0 1) (actualGraph v 0 2) (actualGraph v 0 3) (actualGraph v 0 4)
    (actualGraph v 1 2) (actualGraph v 1 3) (actualGraph v 1 4)
    (actualGraph v 2 3) (actualGraph v 2 4) (actualGraph v 3 4) := by
  classical
  funext i j
  fin_cases i <;> fin_cases j
  · change actualGraph v 0 0 = false
    simp [actualGraph]
  · rfl
  · rfl
  · rfl
  · rfl
  · change actualGraph v 1 0 = actualGraph v 0 1
    exact actualGraph_symm v 1 0
  · change actualGraph v 1 1 = false
    simp [actualGraph]
  · rfl
  · rfl
  · rfl
  · change actualGraph v 2 0 = actualGraph v 0 2
    exact actualGraph_symm v 2 0
  · change actualGraph v 2 1 = actualGraph v 1 2
    exact actualGraph_symm v 2 1
  · change actualGraph v 2 2 = false
    simp [actualGraph]
  · rfl
  · rfl
  · change actualGraph v 3 0 = actualGraph v 0 3
    exact actualGraph_symm v 3 0
  · change actualGraph v 3 1 = actualGraph v 1 3
    exact actualGraph_symm v 3 1
  · change actualGraph v 3 2 = actualGraph v 2 3
    exact actualGraph_symm v 3 2
  · change actualGraph v 3 3 = false
    simp [actualGraph]
  · rfl
  · change actualGraph v 4 0 = actualGraph v 0 4
    exact actualGraph_symm v 4 0
  · change actualGraph v 4 1 = actualGraph v 1 4
    exact actualGraph_symm v 4 1
  · change actualGraph v 4 2 = actualGraph v 2 4
    exact actualGraph_symm v 4 2
  · change actualGraph v 4 3 = actualGraph v 3 4
    exact actualGraph_symm v 4 3
  · change actualGraph v 4 4 = false
    simp [actualGraph]

private theorem zero_slack_of_no_edge (v : ZeroSum E3) (i j : I) (hij : i≠j)
    (h : ¬actualGraph v i j=true) : C53Slack.delta v.val i j=0 := by
  have hpair : ‖v.val i+v.val j‖^2=1 := by
    by_contra hn
    exact h ((edge_iff v i j).2 ⟨hij,hn⟩)
  simp [C53Slack.delta,hpair]

theorem no_isolated (v : ZeroSum E3) (hm : C53.maximizes lengthSum zeroBody v.val) :
    NoIsolated (actualGraph v) := by
  classical
  intro i
  by_contra hn
  have h0 : C53Slack.degree v.val i=0 := by
    unfold C53Slack.degree
    apply Finset.sum_eq_zero
    intro j hj
    have hij : i≠j := Ne.symm (Finset.ne_of_mem_erase hj)
    exact zero_slack_of_no_edge v i j hij (fun h => hn ⟨j,hij,h⟩)
  exact C53Slack.no_zero_degree v.val hm.1 (strict_slack_at_maximum v hm) i h0

theorem no_common (v : ZeroSum E3) (hm : C53.maximizes lengthSum zeroBody v.val) :
    NoCommon (actualGraph v) := by
  classical
  intro i
  by_contra hn
  have h0 : ∀ j k : I, j≠k → j≠i → k≠i → C53Slack.delta v.val j k=0 := by
    intro j k hjk hj hk
    exact zero_slack_of_no_edge v j k hjk (fun h => hn ⟨j,k,hjk,hj,hk,h⟩)
  have hdeg : ∀ j : I, j≠i → C53Slack.degree v.val j=C53Slack.delta v.val j i := by
    intro j hj
    unfold C53Slack.degree
    apply Finset.sum_eq_single i
    · intro k hk hki
      exact h0 j k (Ne.symm (Finset.ne_of_mem_erase hk)) hj hki
    · intro h
      exact False.elim (h (by simp [Ne.symm hj]))
  have hsum : (∑ j ∈ Finset.univ.erase i, C53Slack.degree v.val j)=C53Slack.degree v.val i := by
    calc
      _ = ∑ j ∈ Finset.univ.erase i, C53Slack.delta v.val j i := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hdeg j (Finset.ne_of_mem_erase hj)
      _ = C53Slack.degree v.val i := by
        unfold C53Slack.degree
        exact Finset.sum_congr rfl (fun j _ => C53Slack.delta_symm v.val j i)
  have he := Finset.sum_erase_add (Finset.univ : Finset I)
    (fun j => C53Slack.degree v.val j) (Finset.mem_univ i)
  rw [hsum] at he
  have hT : C53Slack.degree v.val i=C53Slack.T v.val := by
    unfold C53Slack.T
    linarith only [he]
  exact C53Slack.no_common_vertex v.val hm.1.1 (strict_slack_at_maximum v hm) i hT

private def relabelZero (π : Equiv.Perm I) (v : ZeroSum E3) : ZeroSum E3 :=
  ⟨C53Nondegenerate.relabel π v.val, by
    change total (C53Nondegenerate.relabel π v.val)=0
    rw [C53Nondegenerate.relabel_total]
    exact v.property⟩

private theorem relabel_edge (v : ZeroSum E3) (π : Equiv.Perm I) (i j : I)
    (h : actualGraph v (π i) (π j)=true) : inactive (relabelZero π v) i j :=
  ((edge_iff v (π i) (π j)).1 h).2

/-- All labelings of a forbidden four-cycle are excluded at a genuine
maximizer; no explicit rank or stress hypothesis survives here. -/
theorem no_square (v : ZeroSum E3) (hm : C53.maximizes lengthSum zeroBody v.val) :
    ¬HasSubgraph (actualGraph v) square := by
  rintro ⟨π,hπ⟩
  let w := relabelZero π v
  have hw : C53.maximizes lengthSum zeroBody w.val := C53Nondegenerate.relabel_maximum π v.val hm
  obtain ⟨hsur,l,hker,hl,hn,hkl,hno⟩ := kernel_at_maximum w hw
  exact square_impossible w l hw (C53FeasibleFamily.positive_at_maximum w.val hw)
    hsur hker hl hn hkl hno
    (relabel_edge v π 0 1 (hπ 0 1 (by decide)))
    (relabel_edge v π 0 3 (hπ 0 3 (by decide)))
    (relabel_edge v π 1 2 (hπ 1 2 (by decide)))
    (relabel_edge v π 2 3 (hπ 2 3 (by decide)))

theorem no_bowtie (v : ZeroSum E3) (hm : C53.maximizes lengthSum zeroBody v.val) :
    ¬HasSubgraph (actualGraph v) bowtie := by
  rintro ⟨π,hπ⟩
  let w := relabelZero π v
  have hw : C53.maximizes lengthSum zeroBody w.val := C53Nondegenerate.relabel_maximum π v.val hm
  obtain ⟨hsur,l,hker,hl,hn,hkl,hno⟩ := kernel_at_maximum w hw
  exact bowtie_impossible w l hw (C53FeasibleFamily.positive_at_maximum w.val hw)
    hsur hker hl hn hkl hno
    (relabel_edge v π 0 1 (hπ 0 1 (by decide)))
    (relabel_edge v π 0 2 (hπ 0 2 (by decide)))
    (relabel_edge v π 0 3 (hπ 0 3 (by decide)))
    (relabel_edge v π 0 4 (hπ 0 4 (by decide)))
    (relabel_edge v π 1 2 (hπ 1 2 (by decide)))
    (relabel_edge v π 3 4 (hπ 3 4 (by decide)))

theorem no_cycle (v : ZeroSum E3) (hm : C53.maximizes lengthSum zeroBody v.val) :
    ¬HasSubgraph (actualGraph v) cycle := by
  rintro ⟨π,hπ⟩
  let w := relabelZero π v
  have hw : C53.maximizes lengthSum zeroBody w.val := C53Nondegenerate.relabel_maximum π v.val hm
  obtain ⟨_,l,hker,hl,hn,hkl,hno⟩ := kernel_at_maximum w hw
  exact five_cycle_impossible w l hw (C53FeasibleFamily.positive_at_maximum w.val hw)
    hker hl hn hkl hno
    (relabel_edge v π 0 1 (hπ 0 1 (by decide)))
    (relabel_edge v π 1 2 (hπ 1 2 (by decide)))
    (relabel_edge v π 2 3 (hπ 2 3 (by decide)))
    (relabel_edge v π 3 4 (hπ 3 4 (by decide)))
    (relabel_edge v π 4 0 (hπ 4 0 (by decide)))

/-- Lemma 12: the actual graph of any maximum is a cross-partition or one
of the five exact graph types, up to a permutation. -/
theorem classify_maximum (v : ZeroSum E3) (hm : C53.maximizes lengthSum zeroBody v.val) :
    Covered (actualGraph v) := by
  have hg : Good (actualGraph v) := ⟨no_isolated v hm,no_common v hm,
    no_square v hm,no_bowtie v hm,no_cycle v hm⟩
  rw [actual_bits v] at hg ⊢
  exact finite_cover _ _ _ _ _ _ _ _ _ _ hg

/-- Paper X, with its original 2+3 partition and unit cross pairs. -/
def CrossLocus : Set (Tuple E3) := { v | v∈zeroBody ∧
  ∃ π : Equiv.Perm I, ∀ i j : I, i.val<2 → 2≤j.val → ‖v (π i)+v (π j)‖=1 }

theorem cross_mem (v : ZeroSum E3) (hv : v.val∈zeroBody) (h : Cross (actualGraph v)) :
    v.val∈CrossLocus := by
  obtain ⟨π,hπ⟩ := h
  refine ⟨hv,π,?_⟩
  intro i j hi hj
  have hij : π i≠π j := by
    intro h
    have he := π.injective h
    subst j
    omega
  have hs := zero_slack_of_no_edge v (π i) (π j) hij (by rw [hπ i j hi hj]; decide)
  have he : ‖v.val (π i)+v.val (π j)‖^2=1 := by unfold C53Slack.delta at hs; linarith
  have he' := congrArg Real.sqrt he
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_one] using he'

/-- Relabeling converts an exact graph isomorphism into the canonical
labeled hypothesis used by each of Lemmas 13–17. -/
theorem exact_relabel (v : ZeroSum E3) (T : Graph) (h : HasExact (actualGraph v) T)
    (hm : C53.maximizes lengthSum zeroBody v.val) :
    ∃ w : ZeroSum E3, C53.maximizes lengthSum zeroBody w.val ∧ actualGraph w=T := by
  obtain ⟨π,hπ⟩ := h
  refine ⟨relabelZero π v,C53Nondegenerate.relabel_maximum π v.val hm,?_⟩
  funext i j
  have hh : actualGraph (relabelZero π v) i j=actualGraph v (π i) (π j) := by
    classical
    simp [actualGraph,relabelZero,C53Nondegenerate.relabel,inactive,π.injective.eq_iff]
  exact hh.trans (hπ i j)

/-- This is the logical combination in Lemma 18. Its five premises are the
five actual graph exclusions, not local arithmetic certificates. -/
theorem global_coverage_of_five
    (hpath : ∀ v : ZeroSum E3, C53.maximizes lengthSum zeroBody v.val → actualGraph v=path → False)
    (hfork : ∀ v : ZeroSum E3, C53.maximizes lengthSum zeroBody v.val → actualGraph v=fork → False)
    (hleaves : ∀ v : ZeroSum E3, C53.maximizes lengthSum zeroBody v.val → actualGraph v=leaves → False)
    (hbull : ∀ v : ZeroSum E3, C53.maximizes lengthSum zeroBody v.val → actualGraph v=bull → False)
    (htail : ∀ v : ZeroSum E3, C53.maximizes lengthSum zeroBody v.val → actualGraph v=tail → False) :
    ∀ v : Tuple E3, C53.maximizes lengthSum zeroBody v → v∈CrossLocus := by
  intro v hm
  let w : ZeroSum E3 := ⟨v,hm.1.1⟩
  rcases classify_maximum w hm with hc|hp|hf|hl|hb|ht
  · exact cross_mem w hm.1 hc
  · obtain ⟨u,hu,he⟩ := exact_relabel w path hp hm
    exact False.elim (hpath u hu he)
  · obtain ⟨u,hu,he⟩ := exact_relabel w fork hf hm
    exact False.elim (hfork u hu he)
  · obtain ⟨u,hu,he⟩ := exact_relabel w leaves hl hm
    exact False.elim (hleaves u hu he)
  · obtain ⟨u,hu,he⟩ := exact_relabel w bull hb hm
    exact False.elim (hbull u hu he)
  · obtain ⟨u,hu,he⟩ := exact_relabel w tail ht hm
    exact False.elim (htail u hu he)

#print axioms finite_cover
#print axioms classify_maximum
#print axioms global_coverage_of_five
end
end C53GraphLift
