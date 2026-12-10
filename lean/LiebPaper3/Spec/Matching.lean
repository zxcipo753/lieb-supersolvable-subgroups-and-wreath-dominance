module
public import LiebPaper3.Finite

@[expose] public section
namespace LiebPaper3.Matching

/-- Edges and vertex sets are encoded by their characteristic bits. -/
def mask (vertices : List Nat) := vertices.foldl (fun acc v => acc ||| (1 <<< v)) 0
def edges (p : Nat) := (subsets 2 (List.range p)).map mask

def disjointEdges : List Nat → Bool
  | [] => true
  | e::es => es.all (fun f => e &&& f == 0) && disjointEdges es

def matchings (k : Nat) (es : List Nat) := (subsets k es).filter disjointEdges

def movedEdges (p : Nat) (g : Aff) : List Nat :=
  ((List.range p).filterMap fun i =>
    let j := act p g i
    if i == j then none else some (mask [i,j])).eraseDups

structure Row where
  cycles : List Nat
  moved : List Nat
  pairs : List (List Nat)
  triples : List (List Nat)

def row (p : Nat) (g : Aff) : Row :=
  let es := movedEdges p g
  ⟨cycleType p (act p g), es, matchings 2 es, matchings 3 es⟩

def rows (p : Nat) := (nonidentity p).map (row p)

/-- Every edge occurs a positive, common number of times. -/
def uniform (es : List Nat) (choices : List (List Nat)) : Bool :=
  let counts := es.map fun e => choices.countP (·.contains e)
  match counts with
  | [] => false
  | c::cs => c > 0 && cs.all (· == c)

def sevenCounts : List (List Nat × Nat × Nat × Nat) :=
  [([1,2,2,2],7,3,1), ([1,6],14,9,2), ([7],6,14,7), ([1,3,3],14,9,0)]

def validRow (p : Nat) (r : Row) : Bool :=
  uniform r.moved r.pairs &&
  (if p == 5 then r.triples.isEmpty else
    sevenCounts.any (fun (cs, _, n₂, n₃) =>
      r.cycles == cs && r.pairs.length == n₂ && r.triples.length == n₃) &&
    (if r.triples.isEmpty then r.cycles == [1,3,3] else uniform r.moved r.triples))

def cycleInventory (p : Nat) (rs : List Row) : Bool :=
  let table := if p == 5 then [([1,2,2],5), ([1,4],10), ([5],4)]
    else sevenCounts.map fun (cs,n,_,_) => (cs,n)
  table.all fun (cs,n) => rs.countP (·.cycles == cs) == n

/-- The charge of this labelled pair, summing one reciprocal per containing graph. -/
def charge (rs : List Row) (pair : List Nat) : Q :=
  (rs.filterMap fun r =>
    if pair.all r.moved.contains then some (q 1 r.pairs.length) else none).sum

def weightTable (p : Nat) : List (Q × Nat) :=
  if p == 5 then [(1,5),(q 7 5,10)] else [(q 1 3,21),(q 23 63,42),(q 4 9,42)]

def inventory (p : Nat) : Bool :=
  let rs := rows p
  let ps := matchings 2 (edges p)
  let ws := ps.map (charge rs)
  let total := (rs.map fun r => q 1 (2 ^ matchingNumber r.cycles - 1)).sum
  let actions := (affineGroup p).map fun g => (List.range p).map (act p g)
  actions.eraseDups.length == p*(p-1) && actions.all (fun g => sortNat g == List.range p) &&
    rs.length == p*(p-1)-1 && cycleInventory p rs && rs.all (validRow p) &&
    ps.length == 3 * choose p 4 && ps.length == (if p == 5 then 15 else 105) &&
    (weightTable p).all (fun (w,n) => ws.count w == n) &&
    ws.all (fun w => 0 < w) &&
    total == (if p == 5 then q 19 3 else q 14 3 + q 27 7) && 1 < total

def incidence (p k : Nat) : Bool :=
  let sets := (subsets k (List.range p)).map mask
  (matchings 2 (edges p)).all (fun pair =>
    let support := pair.foldl (· ||| ·) 0
    sets.countP (fun s => s &&& support == support) == choose (p-4) (k-4)) &&
  (edges p).all (fun e =>
    sets.countP (fun s => s &&& e == e) == choose (p-2) (k-2) &&
    sets.countP (fun s => s &&& e == 0) == choose (p-2) k)

def averaging : Prop :=
  (1-q 5 28) * q 2 5 + q 5 28 * 6 = q 7 5 ∧
  q 2 (choose 7 4) = q 2 35 ∧ q (6*choose 3 1) (choose 7 5) = q 6 7 ∧
  q 5 18 * q (choose 5 4) (choose 7 4) = q 5 126 ∧
  q 1 2 * q 1 (choose 7 5) = q 1 42 ∧ q (-(2 * (choose 5 3 : Int))) (choose 7 5) = q (-20) 21 ∧
  weight7 1 = q 121 756 ∧ weight7 8 = q 61 126 ∧ 0 ≤ weight7 1 ∧ weight7 8 ≤ 1 ∧
  q 1 42 - q 5 126 = q (-1) 63 ∧ q 5 108 * (q 1 42 - q 5 126) = q (-5) 6804 ∧
  (let s := q 3 4; 2*s*(1-q 5 18*s) = q 19 16 ∧ 1 ≤ q 19 16) ∧
  (let s : Q := 3; 2*s*(1-q 5 18*s) = 1) ∧ q 2 3 / (1+q 2 3*q 3 4) = q 4 9

end LiebPaper3.Matching
