module
public import LiebPaper3.Finite

@[expose] public section
namespace LiebPaper3.Affine

def bits (xs : List Nat) := xs.foldl (fun acc i => acc ||| (1 <<< i)) 0

/-- With predecessor j fixed, encode the central and outgoing vertices by i*p+t.
The allowed list includes t=j. Equality of support AND cardinality with the
distinct allowed indices detects missing and repeated triples. -/
def twoPoint (p j : Nat) : Bool :=
  let verts := List.range p
  let actual := (affineGroup p).filterMap fun g =>
    let i := act p g j
    if i == j then none else some (i*p + act p g i)
  let allowed := (verts.erase j).flatMap fun i => (verts.erase i).map (i*p + ·)
  actual.length == (p-1)^2 && actual.length == allowed.length && bits actual == bits allowed

def medium (p count : Nat) : Bool :=
  let group := affineGroup p
  let gs := nonidentity p
  -- The first two images distinguish the maps.
  let keys := group.map fun g => act p g 0 * p + act p g 1
  let wanted := (List.range p).flatMap fun i => ((List.range p).erase i).map (i*p+·)
  group.length == count+1 && gs.length == count && keys.length == wanted.length &&
    bits keys == bits wanted && gs.all (fun g =>
      let cs := cycleType p (act p g)
      let nontrivial := cs.filter (1 < ·)
      cs.sum == p && p - cs.count 1 ≥ 10 && matchingNumber cs ≥ 4 &&
        nontrivial.eraseDups.length == 1) &&
    (List.range p).all (twoPoint p) && q 5 2 ≤ q (p-1) 4 && q p (p-1) ≤ q 11 10

def factorialTail := q 1 32 + q 2 3 * q 1 8

def endpoint (s : Nat) : Bool :=
  let u := (s : Q) + factorialTail
  let v := ((s+1 : Nat) : Q) + factorialTail
  u^2 < q 10 11 * ((factorial (s+1) - 1 : Nat) : Q) &&
    v^2 ≤ q 9 4 * u^2 && factorial (s+2) - 1 ≥ 4*(factorial (s+1)-1)

def rowConstants : Prop :=
  (oneTo 4).all (fun j => (5-j)*choose 4 j > 0) = true ∧
  (q 4 3)^4 > 3 ∧ q 341 (3^5) = q 341 243 ∧ q 341 243 < 2 ∧ factorialTail = q 11 96 ∧
  (q 1 2)^5 < (q 3 16)^2 ∧
  (let b := 1 + q 3 16 + factorialTail; b = q 125 96 ∧ b^2 < q 20 11) ∧
  (List.range' 2 17).all endpoint = true

/-- Exact T₂, accumulated from the histogram of actual cycle-matching numbers. -/
def primeTest (p : Nat) : Bool :=
  let ms := (nonidentity p).map fun g => matchingNumber (cycleType p (act p g))
  let charge := ((oneTo (p/2)).map fun m => q (ms.count m) (2^m-1)).sum
  ms.length == p*(p-1)-1 && ms.all (fun m => 10 ≤ m && m ≤ p/2) &&
    (p != 23 || ms.contains 10) && 2^10 ≥ p*(p-1) && charge ≤ 1

end LiebPaper3.Affine
