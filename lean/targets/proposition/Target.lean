import Mathlib.Data.List.Basic

/-- A permutation in Stanley word coordinates. Letters are zero-based. -/
def Kagey53.Word (size : Nat) := { letters : List Nat // letters.Perm (List.range size) }

/-- The color at each letter and the Stanley word of the underlying permutation. -/
abbrev Kagey53.Colored (k n : Nat) := (Fin n → Fin k) × Kagey53.Word n

abbrev Kagey53.Input (k n : Nat) := Kagey53.Word (k * n) × Kagey53.Colored k n

def Kagey53.asWord (size : Nat) (letters : List Nat) : Option (Kagey53.Word size) :=
  if valid : letters.Perm (List.range size) then some ⟨letters, valid⟩ else none

/-- Cut the Stanley word at the successive left-to-right record letters. -/
def Kagey53.cycles (letters : List Nat) : List (List Nat) :=
  match letters with
  | [] => []
  | first :: rest => scan first [first] [] rest
where
  scan (record : Nat) (currentRev : List Nat) (completeRev : List (List Nat)) :
      List Nat → List (List Nat)
    | [] => (currentRev.reverse :: completeRev).reverse
    | letter :: remaining =>
      if record < letter then
        scan letter [letter] (currentRev.reverse :: completeRev) remaining
      else
        scan record (letter :: currentRev) completeRev remaining

def Kagey53.kCycles (k : Nat) {n : Nat} (π : Kagey53.Word (k * n)) : Nat :=
  (Kagey53.cycles π.val).countP (fun cycle => cycle.length == k)

def Kagey53.coloredFixedPoints {k n : Nat} (σ : Kagey53.Colored k n) : Nat :=
  (Kagey53.cycles σ.2.val).countP fun cycle =>
    match cycle with
    | [letter] => if h : letter < n then (σ.1 ⟨letter, h⟩).val == 0 else false
    | _ => false

def Kagey53.blocksOf (k : Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | count + 1, word =>
    let (block, rest) := word.splitAt k
    block :: Kagey53.blocksOf k count rest

def Kagey53.leader (block : List Nat) : Nat := block.foldl max 0

def Kagey53.shiftLeft (shift : Nat) (block : List Nat) : List Nat :=
  block.drop shift ++ block.take shift

/-- From the start of this block to the next record after its leader.
    The word boundary serves as the sentinel. -/
def Kagey53.distanceFromBlockStart (k prefixMax : Nat) (suffix : List Nat) : Nat :=
  k + suffix.findIdx (fun letter => prefixMax < letter)

/-- For each block, pair its leader with the distance to the next record. -/
def Kagey53.leaderDistances (k : Nat) (prefixMax : Nat) :
    List (List Nat) → List (Nat × Nat)
  | [] => []
  | block :: rest =>
    let head := Kagey53.leader block
    let nextMax := max prefixMax head
    let distance := Kagey53.distanceFromBlockStart k nextMax rest.flatten - block.idxOf head
    (head, distance) :: Kagey53.leaderDistances k nextMax rest

/-- Definitions 1.6–1.10. The first output holds the cycles of δ in canonical order. -/
def Kagey53.encode {k n : Nat} (hk : 0 < k) (π : Kagey53.Word (k * n)) :
    Option (List (List Nat) × Kagey53.Colored k n) := do
  let blocks := Kagey53.blocksOf k n π.val
  let canonicalBlocks := blocks.map fun block =>
    Kagey53.shiftLeft (block.idxOf (Kagey53.leader block)) block
  let δ := canonicalBlocks.mergeSort (fun left right => Kagey53.leader left ≤ Kagey53.leader right)
  let distances := Kagey53.leaderDistances k 0 blocks
  let rankedDistances := distances.mergeSort (fun left right => left.1 ≤ right.1)
  let ranks := distances.map fun (head, _) =>
    distances.countP (fun entry => entry.1 < head)
  let τ ← Kagey53.asWord n ranks
  if h : rankedDistances.length = n then
    let colors (i : Fin n) : Fin k :=
      let distance := rankedDistances[i.val]'(by simpa only [h] using i.isLt)
      ⟨distance.2 % k, Nat.mod_lt _ hk⟩
    some (δ, colors, τ)
  else
    none

/-- Rotate the canonical blocks from right to left, in the order specified by τ. -/
def Kagey53.restoreBlocks {k n : Nat} (colors : Fin n → Fin k) (prefixMax : Nat) :
    List (Fin n × List Nat) → List Nat
  | [] => []
  | (rank, block) :: rest =>
    let nextMax := max prefixMax (Kagey53.leader block)
    let suffix := Kagey53.restoreBlocks colors nextMax rest
    let distance := Kagey53.distanceFromBlockStart k nextMax suffix
    let shift := ((colors rank).val + k - distance % k) % k
    Kagey53.shiftLeft shift block ++ suffix

/-- Definition 3.6 in Stanley word coordinates. -/
def Kagey53.decode {k n : Nat} (δ : List (List Nat)) (σ : Kagey53.Colored k n) :
    Option (Kagey53.Word (k * n)) := do
  let ordered ← σ.2.val.mapM fun rank => do
    if h : rank < n then
      let block ← δ[rank]?
      some (⟨rank, h⟩, block)
    else
      none
  Kagey53.asWord (k * n) (Kagey53.restoreBlocks σ.1 0 ordered)

/-- Theorem 1.4, with the permutation coordinate first as in Kagey's (5.7). -/
def Kagey53.swapStatistics {k n : Nat} (hk : 0 < k) (input : Kagey53.Input k n) :
    Option (Kagey53.Input k n) := do
  let (δ, σ) ← Kagey53.encode hk input.1
  let π' ← Kagey53.decode δ input.2
  some (π', σ)

/-- The specified algorithm gives an output on every input, exchanges the two
    statistics, and returns the input when applied again to its output. -/
def wishpool_target_prop : Prop :=
  ∀ (k n : Nat) (hk : 0 < k), 0 < n →
    ∀ input : Kagey53.Input k n,
      ∃ output : Kagey53.Input k n,
        Kagey53.swapStatistics hk input = some output ∧
        Kagey53.kCycles k output.1 = Kagey53.coloredFixedPoints input.2 ∧
        Kagey53.coloredFixedPoints output.2 = Kagey53.kCycles k input.1 ∧
        Kagey53.swapStatistics hk output = some input
