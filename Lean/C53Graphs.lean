import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.FinCases

/-! Finite combinatorial part of Lemma 12. Bits represent the ten unordered
edges 01,02,03,04,12,13,14,23,24,34. A mask contains a subgraph iff its
bitwise intersection with that subgraph equals the subgraph mask.
All finite checks use kernel-reducible `decide`, not native computation.
Analytic derivation of admissibility from a maximizer is separate. -/
namespace C53Graphs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Edge := Nat × Nat

def edges : List Edge := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def edgeWeight (e : Edge) : Nat :=
  match min e.1 e.2, max e.1 e.2 with
  | 0,1 => 1
  | 0,2 => 2
  | 0,3 => 4
  | 0,4 => 8
  | 1,2 => 16
  | 1,3 => 32
  | 1,4 => 64
  | 2,3 => 128
  | 2,4 => 256
  | 3,4 => 512
  | _,_ => 0

def maskOf (es : List Edge) : Nat := es.foldl (fun a e => a ||| edgeWeight e) 0

def permute (p : List Nat) (es : List Edge) : List Edge :=
  es.map (fun e => (p[e.1]!, p[e.2]!))

-- The structurally recursive specification enumerates the same permutations
-- as List.permutations, in a different order (permutations_perm_permutations').
def relabelings : List (List Nat) := ([0,1,2,3,4] : List Nat).permutations'

def orbit (es : List Edge) : List Nat := relabelings.map (fun p => maskOf (permute p es))

-- The lists below are accelerators, not assumptions: their two-way
-- equality of membership with the relabeling orbits is checked below.
def starTemplate : List Edge := [(0,1),(0,2),(0,3),(0,4)]
def starMasks : List Nat := [15,113,402,676,840]
theorem star_orbit_check :
    (orbit starTemplate).all (fun m => starMasks.contains m) = true ∧
    starMasks.all (fun m => (orbit starTemplate).contains m) = true := by decide +kernel

def cutTemplate : List Edge := [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]
def cutMasks : List Nat := [126,413,483,492,683,725,730,822,825,839]
theorem cut_orbit_check :
    (orbit cutTemplate).all (fun m => cutMasks.contains m) = true ∧
    cutMasks.all (fun m => (orbit cutTemplate).contains m) = true := by decide +kernel

def squareTemplate : List Edge := [(0,1),(1,2),(2,3),(0,3)]
def squareMasks : List Nat := [54,90,108,149,163,281,323,396,480,553,581,650,720,774,816]
theorem square_orbit_check :
    (orbit squareTemplate).all (fun m => squareMasks.contains m) = true ∧
    squareMasks.all (fun m => (orbit squareTemplate).contains m) = true := by decide +kernel

def bowtieTemplate : List Edge := [(0,1),(1,2),(0,2),(0,3),(3,4),(0,4)]
def bowtieMasks : List Nat := [207,249,303,373,442,470,543,627,700,742,860,874,915,933,969]
theorem bowtie_orbit_check :
    (orbit bowtieTemplate).all (fun m => bowtieMasks.contains m) = true ∧
    bowtieMasks.all (fun m => (orbit bowtieTemplate).contains m) = true := by decide +kernel

def cycleTemplate : List Edge := [(0,1),(1,2),(2,3),(3,4),(0,4)]
def cycleMasks : List Nat := [220,234,316,358,425,453,570,598,665,707,789,803]
theorem cycle_orbit_check :
    (orbit cycleTemplate).all (fun m => cycleMasks.contains m) = true ∧
    cycleMasks.all (fun m => (orbit cycleTemplate).contains m) = true := by decide +kernel

def pathTemplate : List Edge := [(0,1),(1,2),(2,3),(3,4)]
def pathMasks : List Nat := [58,60,86,92,102,106,153,156,169,170,195,197,202,204,212,216,226,232,277,284,291,294,297,300,308,312,325,326,354,356,389,393,417,424,449,452,533,534,537,538,547,554,562,568,579,582,594,596,643,649,657,664,705,706,771,773,785,788,801,802]
theorem path_orbit_check :
    (orbit pathTemplate).all (fun m => pathMasks.contains m) = true ∧
    pathMasks.all (fun m => (orbit pathTemplate).contains m) = true := by decide +kernel

def forkTemplate : List Edge := [(0,1),(1,2),(1,3),(3,4)]
def forkMasks : List Nat := [29,30,43,46,57,71,78,85,99,114,116,120,139,141,154,172,209,210,225,228,263,269,278,305,306,332,353,360,387,401,404,408,418,420,450,456,519,523,550,561,564,586,593,600,645,658,660,673,674,680,708,712,777,786,792,804,808,833,834,836]
theorem fork_orbit_check :
    (orbit forkTemplate).all (fun m => forkMasks.contains m) = true ∧
    forkMasks.all (fun m => (orbit forkTemplate).contains m) = true := by decide +kernel

def leavesTemplate : List Edge := [(0,1),(0,2),(1,2),(0,3),(0,4)]
def leavesMasks : List Nat := [31,47,79,115,117,121,143,241,271,369,403,406,410,434,466,527,625,677,678,684,692,740,841,842,844,856,872,914,932,968]
theorem leaves_orbit_check :
    (orbit leavesTemplate).all (fun m => leavesMasks.contains m) = true ∧
    leavesMasks.all (fun m => (orbit leavesTemplate).contains m) = true := by decide +kernel

def bullTemplate : List Edge := [(0,1),(0,2),(1,2),(0,3),(1,4)]
def bullMasks : List Nat := [59,61,87,93,103,107,155,158,173,174,211,229,242,244,279,286,307,333,334,361,370,376,391,395,422,433,436,458,465,472,551,558,565,587,590,601,628,632,647,653,662,689,690,716,737,744,779,781,794,812,849,850,865,868,916,920,930,936,962,964]
theorem bull_orbit_check :
    (orbit bullTemplate).all (fun m => bullMasks.contains m) = true ∧
    bullMasks.all (fun m => (orbit bullTemplate).contains m) = true := by decide +kernel

def tailTemplate : List Edge := [(0,1),(0,2),(1,2),(0,3),(3,4)]
def tailMasks : List Nat := [185,186,188,199,203,205,206,214,217,230,233,248,295,299,301,302,309,314,341,342,348,357,362,372,421,426,440,454,457,468,535,539,541,542,563,572,595,604,611,614,618,626,659,668,696,710,713,738,787,796,805,810,852,866,899,901,905,913,929,961]
theorem tail_orbit_check :
    (orbit tailTemplate).all (fun m => tailMasks.contains m) = true ∧
    tailMasks.all (fun m => (orbit tailTemplate).contains m) = true := by decide +kernel

def containsSubgraph (g m : Nat) : Bool := (g &&& m) == m

def admissible (g : Nat) : Bool :=
  (starMasks.all (fun m => (g &&& m) != 0 && (g &&& m) != g)) &&
  !(squareMasks.any (containsSubgraph g)) &&
  !(bowtieMasks.any (containsSubgraph g)) &&
  !(cycleMasks.contains g)

def hasCrossPartition (g : Nat) : Bool := cutMasks.any (fun m => (g &&& m) == 0)

def classified (g : Nat) : Bool :=
  hasCrossPartition g || pathMasks.contains g || forkMasks.contains g ||
    leavesMasks.contains g || bullMasks.contains g || tailMasks.contains g

/-- The exhaustive check is divided into 32 blocks of 32 masks. -/
private theorem cover_block (b : Fin 32) : ∀ k : Fin 32,
    admissible (32*b.val+k.val) = true → classified (32*b.val+k.val) = true := by
  fin_cases b <;> decide

/-- Combinatorial conclusion of Lemma 12, under its already explicit
forbidden-subgraph and degree hypotheses. It applies to all 1024 masks. -/
theorem finite_graph_cover (g : Fin 1024) (hg : admissible g.val = true) :
    classified g.val = true := by
  let b : Fin 32 := ⟨g.val / 32, by omega⟩
  let k : Fin 32 := ⟨g.val % 32, by omega⟩
  have he : 32*b.val+k.val = g.val := by dsimp [b,k]; omega
  have h := cover_block b k
  rw [he] at h
  exact h hg

#print axioms finite_graph_cover
#print axioms star_orbit_check
#print axioms cut_orbit_check
#print axioms square_orbit_check
#print axioms bowtie_orbit_check
#print axioms cycle_orbit_check
#print axioms path_orbit_check
#print axioms fork_orbit_check
#print axioms leaves_orbit_check
#print axioms bull_orbit_check
#print axioms tail_orbit_check

end C53Graphs
