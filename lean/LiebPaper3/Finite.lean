module
public import LiebPaper3.RatExact

@[expose] public section
namespace LiebPaper3

def oneTo (n : Nat) := List.range' 1 n

/-- All k-element subsets, retaining the order of the input labels. -/
def subsets {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x::xs => (subsets k xs).map (x :: ·) ++ subsets (k+1) xs

/-- One-line permutations by insertion of the first letter into each possible slot. -/
def permutations {α : Type} : List α → List (List α)
  | [] => [[]]
  | x::xs => (permutations xs).flatMap fun p => (List.range (p.length+1)).map (p.insertIdx · x)

abbrev Aff := Nat × Nat
def affineGroup (p : Nat) : List Aff :=
  (oneTo (p-1)).flatMap fun a => (List.range p).map (a, ·)
def nonidentity (p : Nat) := (affineGroup p).filter (· != (1, 0))
def act (p : Nat) (g : Aff) (i : Nat) := (g.1 * i + g.2) % p

/-- Insertion sort on the short lists of cycle lengths and vertex labels. -/
def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::insertNat x ys

def sortNat (xs : List Nat) := xs.foldr insertNat []

/-- Mark an orbit on labelled vertices. The degree bounds its length for every permutation. -/
def walk (f : Nat → Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, _, seen => (seen, 0)
  | fuel+1, i, seen =>
    if seen.testBit i then (seen, 0)
    else
      let (mask, len) := walk f fuel (f i) (seen ||| (1 <<< i))
      (mask, len+1)

def cycleType (n : Nat) (f : Nat → Nat) : List Nat :=
  let (_, lens) := (List.range n).foldl (fun (state : Nat × List Nat) i =>
    if state.1.testBit i then state else
      let (seen, len) := walk f n i state.1
      (seen, len :: state.2)) (0, [])
  sortNat lens

def matchingNumber (cycles : List Nat) := (cycles.map (· / 2)).sum

def weight7 (t : Q) := 5 * (t+4) / 108 - q 1 14

end LiebPaper3
