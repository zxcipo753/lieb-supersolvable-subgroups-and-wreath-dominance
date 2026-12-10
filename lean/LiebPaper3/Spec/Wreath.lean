module
public import LiebPaper3.Finite

@[expose] public section
namespace LiebPaper3.Wreath

/-- Partition a labelled list in every possible way, retaining both subsets. -/
def splits : List Nat → List (List Nat × List Nat)
  | [] => [([],[])]
  | x::xs =>
    let parts := splits xs
    parts.map (fun (ys,zs) => (x::ys,zs)) ++ parts.map (fun (ys,zs) => (ys,x::zs))

/-- Exhaustive count in disjoint-cycle notation. The first unused letter anchors
its cycle, an arbitrary ordered subset follows it, and the complement recurses.
Deleting that cycle recovers a unique branch. Each cycle contributes floor(len/2). -/
def labelled : Nat → List Nat → Nat → Nat
  | _, [], k => if k == 0 then 1 else 0
  | 0, _::_, _ => 0
  | fuel+1, x::xs, k =>
    ((splits xs).map fun (ys,zs) =>
      ((permutations ys).map fun tail =>
        let cost := (x::tail).length/2
        if cost ≤ k then labelled fuel zs (k-cost) else 0).sum).sum

/-- Same labelled subsets, summing equal contributions over possible cycle orders. -/
def weighted : Nat → List Nat → Nat → Nat
  | _, [], k => if k == 0 then 1 else 0
  | 0, _::_, _ => 0
  | fuel+1, _::xs, k =>
    ((splits xs).map fun (ys,zs) =>
      let cost := (ys.length+1)/2
      factorial ys.length * (if cost ≤ k then weighted fuel zs (k-cost) else 0)).sum

/-- The independent recurrence by length of the cycle containing the first point. -/
def recurrence : Nat → Nat → Nat → Nat
  | _, 0, k => if k == 0 then 1 else 0
  | 0, _+1, _ => 0
  | fuel+1, n+1, k =>
    ((oneTo (n+1)).map fun l =>
      choose n (l-1) * factorial (l-1) *
        (if l/2 ≤ k then recurrence fuel (n+1-l) (k-l/2) else 0)).sum

def row (b : Nat) := (List.range (b/2+1)).map (recurrence b b)
def printedRows : List (List Nat) :=
  [[1,1],[1,5],[1,14,9],[1,30,89],[1,55,439,225],
   [1,91,1519,3429],[1,140,4214,24940,11025]]

def c (b : Nat) := if b%2 == 0 then b-1 else b
def wall (b : Nat) := q (c b*(2*b-1)) 3

def coefficientBounds (b : Nat) : Bool :=
  let m := b/2
  let ns := row b
  let first := choose b 2 + 2*choose b 3
  ns.sum == factorial b && ns[1]? == some first && (first : Q) == (m : Q)*wall b &&
    (oneTo m).all (fun k =>
      let denom := 2^k * factorial k * factorial (b-2*k)
      let exactPairs := choose m k * ((List.range k).map (fun j => c b-2*j)).prod
      let finer := (choose m k : Q) * (q (c b*(2*b-k)) 3)^k
      factorial b == denom*exactPairs && ((recurrence b b k : Nat) : Q) ≤ finer &&
        finer ≤ (choose m k : Q)*(wall b)^k)

def rankTwo : Prop :=
  let e := q 11 4
  (((List.range 4).map (fun j => q 1 (factorial j))).sum + q 5 96 < e) ∧
  q (factorial 15) (2^7*factorial 7) = 2027025 ∧ (2027025 : Q) > e^14 ∧
  ((2*7+3 : Nat) : Q) > e^2 ∧ q (2*7+2) 3 > e

def namedWalls : Prop :=
  wall 4 = 7 ∧ (2^3-1 : Q) ≥ wall 4 ∧ wall 5 = 15 ∧ (2^4-1 : Q) ≥ wall 5 ∧
  wall 6 = q 55 3 ∧ (2^5-1 : Q) ≥ wall 6

def quadraticIdentity (s h : Q) : Prop :=
  (1+s*h)*(1+2*s^2*h^2-2*s*(1+h))+s^2*(1+h)^2 =
    (1-s)^2-s*h+s^2*h^2+2*s^3*h^3

end LiebPaper3.Wreath
