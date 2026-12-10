module
public import LiebPaper3.Finite

@[expose] public section
namespace LiebPaper3.Simplex

def eigenvalues (n k : Nat) : List Q := List.replicate k (q n k) ++ List.replicate (n-k) 0

def elementary (j : Nat) (xs : List Q) : Q := ((subsets j xs).map List.prod).sum

/-- Coefficient of X^j in (1+(2-n/k)X)^k (1+2X)^(n-k). -/
def minor (n k j : Nat) : Q :=
  ((List.range (j+1)).map fun i =>
    ((choose k i * choose (n-k) (j-i) : Nat) : Q) *
      (2 - q n k)^i * (2 : Q)^(j-i)).sum

def edgeSum (n k : Nat) := q (n*(n-k)) (2*k)

/-- Residual for an arbitrary weight w on the five-point principal block. -/
def sevenResidual (e₄ e₅ s t w : Q) : Q :=
  (1-w)*(1-e₄/35+5*t*s/126) + w*(1-e₅/21+(t/42-q 20 21)*s)

def remainder (n k : Nat) (t : Q) : Q :=
  let s := edgeSum n k
  let e₄ := minor n k 4
  let e₅ := minor n k 5
  if n == 5 then (23*(1-e₄/5)+5*(1-e₅-2*s))/28 else
    sevenResidual e₄ e₅ s t (weight7 t)

def ratiosFive : List Q := [q 67 35, q 1 30, q 17 210, q 411 4480]
def ratiosSevenOne : List Q :=
  [q 6383 6804, q 7327 34020, q 1033 6804, q 29821 217728, q 558659 4252500, q 2249 17496]
def ratiosSevenEight : List Q :=
  [q 761 567, q 286 2835, q 25 378, q 365 5184, q 26072 354375, q 380 5103]

def vertices (n : Nat) := (oneTo n).flatMap fun k =>
  (if n == 5 then [1] else [1,8]).map fun (t : Nat) => (n,k,t)

def entry (v : Nat × Nat × Nat) : Bool :=
  let (n,k,t) := v
  let xs := eigenvalues n k
  let ds := xs.map (2 - ·)
  let s := edgeSum n k
  let h := remainder n k t
  let table := if n == 5 then ratiosFive else if t == 1 then ratiosSevenOne else ratiosSevenEight
  s == (choose n 2 : Q) - elementary 2 xs &&
    [4,5].all (fun j => minor n k j == elementary j ds) && s/100 ≤ h &&
    (if k == n then s == 0 && h == 0 else
      0 < s && table[k-1]? == some (h/s) && q 1 100 < h/s)

/-- The averaging weight freezes at 8 while the two block bounds keep their actual P. -/
def weightedVertex (k : Nat) (p : Q) : Q :=
  sevenResidual (minor 7 k 4) (minor 7 k 5) (edgeSum 7 k) p (weight7 (min p 8))

end LiebPaper3.Simplex
