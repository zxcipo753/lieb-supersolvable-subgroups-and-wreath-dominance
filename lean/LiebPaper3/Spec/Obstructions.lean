module
public import LiebPaper3.Finite

@[expose] public section
namespace LiebPaper3.Obstructions

/-- Terms x^i y^j with integral coefficients. Like terms are summed on lookup. -/
abbrev Term := Nat × Nat × Int
abbrev Poly := List Term

def coeff (f : Poly) (i j : Nat) : Int :=
  (f.map fun (k,l,c) => if k == i && l == j then c else 0).sum

def multiply (f g : Poly) : Poly :=
  f.flatMap fun (i,j,a) => g.map fun (k,l,b) => (i+k,j+l,a*b)

def zeroPolynomial (f : Poly) := f.all fun (i,j,_) => coeff f i j == 0

def fock (f g : Poly) : Int :=
  (f.map fun (i,j,a) => a * coeff g i j * factorial i * factorial j).sum

def baseForms : List Poly :=
  [[(2,0,1),(1,1,1)],[(0,2,1),(1,1,1)],[(1,1,-1)]]

def lifted (degree : Nat) : List Poly :=
  baseForms.map fun f => f.map fun (i,j,c) => (i+(degree-2),j,c)

def e₂ (fs : List Poly) : Poly :=
  (subsets 2 fs).flatMap fun pair => pair.foldr multiply [(0,0,1)]
def e₃ (fs : List Poly) : Poly := fs.foldr multiply [(0,0,1)]

def gram (fs : List Poly) : List (List Int) := fs.map fun f => fs.map (fock f)

def permanent (a : List (List Q)) : Q :=
  ((permutations (List.range a.length)).map fun π =>
    (π.mapIdx fun i j => (a[i]?.getD [])[j]?.getD 0).prod).sum

def gramPermanent (fs : List Poly) (z : Q) : Q :=
  permanent ((gram fs).map fun row => row.map fun (g : Int) => 1+z*(g : Q))

def moments (n μ₂ μ₃ : Nat) : Q × Q :=
  (q (n*μ₂ + 4*choose n 2) (n^2),
   q (n*μ₃ + 9*μ₂*n*(n-1) + 36*choose n 3) (n^3))

def quadraticData : Prop :=
  zeroPolynomial (e₂ baseForms) = true ∧
  fock baseForms.flatten baseForms.flatten = 5 ∧ fock (e₃ baseForms) (e₃ baseForms) = 240 ∧
  gram baseForms = [[3,1,-1],[1,3,-1],[-1,-1,1]] ∧
  (List.range 4).all (fun k =>
    let z : Q := k
    gramPermanent baseForms z == 6+10*z+6*z^2+18*z^3) = true ∧
  (oneTo 3).map (fun j => factorial (2*j) / 2^j) = [1,6,90]

def quadraticGap : Prop :=
  let n : Nat := 10^6
  let t := q 1 10
  let μ := moments n 6 90
  let diff := gramPermanent baseForms (t^2) -
    (μ.2 + (fock baseForms.flatten baseForms.flatten : Q)*t^2*μ.1 +
      (fock (e₃ baseForms) (e₃ baseForms) : Q)*t^6)
  let formula := 6*t^4 - 222*t^6 - (36+20*t^2)/(n : Q) - q 48 (n*n)
  μ.1 = 2+q 4 n ∧ μ.2 = 6+q 36 n+q 48 (n*n) ∧ diff = formula ∧
    formula = q 21362497 62500000000 ∧ 0 < diff

/-- Independent convolution and permanent evaluations at the explicit parameters
of Proposition 9.1. The ceiling operates on the exact normalized fraction. -/
def higher (a : Nat) : Bool :=
  let fs := lifted a
  let α : Nat := factorial a
  let β : Nat := factorial (a-1)
  let γ : Nat := 2*factorial (a-2)
  let e : Nat := α+β+γ
  let j : Nat := α*γ+2*β^2
  let d : Nat := 2*factorial (3*a-2)+24*factorial (3*a-3)+24*factorial (3*a-4)
  let μ₂ : Nat := factorial (2*a) / α^2
  let μ₃ : Nat := factorial (3*a) / α^3
  let t := q j (2*(j+d+1))
  let l : Nat := (9+e)*μ₂+μ₃
  let threshold := q (2*l) j / t^4
  let n := 1+threshold.ceil.toNat
  let μ := moments n μ₂ μ₃
  let lower := (j : Q)*t^4-(d : Q)*t^6-q l n
  let diff := gramPermanent fs (t*t) - (μ.2+(e : Q)*t^2*μ.1+(d : Q)*t^6)
  zeroPolynomial (e₂ fs) && fock fs.flatten fs.flatten == (e : Int) &&
    fock (e₃ fs) (e₃ fs) == (d : Int) && 0 < t && 0 < lower && lower ≤ diff

/-- Tetrahedral Gram phases, in quarter-turns. Every off-diagonal modulus is
1/sqrt(3). Distinct nonpolar inner products have numerator 1+2ω or its conjugate. -/
def phase (i j : Nat) : Nat :=
  if i == j || i == 0 || j == 0 then 0 else if (j+3-i)%3 == 1 then 1 else 3

def tetraCycles (π : List Nat) := cycleType 4 fun i => π[i]?.getD 0
def evenPerm (π : List Nat) := (4-(tetraCycles π).length)%2 == 0

/-- The four rational coordinates multiply respectively 1, i, 1/sqrt(3), i/sqrt(3). -/
def tetraSum (ps : List (List Nat)) (signed absolute : Bool) : List Q :=
  (List.range 4).map fun component =>
    (ps.map fun π =>
      let m := (π.zipIdx.filter fun (j,i) => j != i).length
      let e : Nat := if absolute then 0 else ((π.mapIdx phase).sum +
        (if signed && !evenPerm π then 2 else 0))%4
      if 2*(m%2)+e%2 == component then q (if e ≥ 2 then -1 else 1) (3^(m/2)) else 0).sum

def tetrahedral : Prop :=
  let ps := permutations (List.range 4)
  let even := ps.filter evenPerm
  let types := even.map tetraCycles
  let p := q (factorial 4 + 8*factorial 1*factorial 3) 27
  let u := 1+q (types.count [2,2]) 9
  let triangleSquare := q ((types.count [1,3])^2 : Nat) 27
  q (1+4-2) 9 = q 1 3 ∧ ps.length = 24 ∧ even.length = 12 ∧
  types.count [1,1,1,1] = 1 ∧ types.count [2,2] = 3 ∧ types.count [1,3] = 8 ∧
  tetraSum ps false false = [p,0,0,0] ∧ tetraSum ps true false = [0,0,0,0] ∧
  tetraSum even false false = [u,0,0,0] ∧ tetraSum even false true = [u,0,q 8 3,0] ∧
  p = q 8 3 ∧ u = q 4 3 ∧ triangleSquare = q 64 27 ∧ p > u ∧ (p-u)^2 < triangleSquare

end LiebPaper3.Obstructions
