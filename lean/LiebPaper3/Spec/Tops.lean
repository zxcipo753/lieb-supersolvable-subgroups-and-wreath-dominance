module
public import LiebPaper3.Finite

@[expose] public section
namespace LiebPaper3.Tops

/-- Trial division up to the square root, with fuel p for totality. -/
def trial (p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel+1, k => if k*k > p then true else p%k != 0 && trial p fuel (k+1)
def isPrime (p : Nat) := 2 ≤ p && trial p p 2
def primes := (List.range' 2 510).filter isPrime

structure PowerRow where
  p : Nat
  d : Nat
  b : Nat
  a : Nat
  m : Nat
  deriving DecidableEq

def makeRow (p d : Nat) : PowerRow :=
  let b := p^d
  ⟨p,d,b,(512+b-1)/b,if p == 2 then (b+3)/4 else (b-b/p+2)/3⟩

def column (d : Nat) : List PowerRow :=
  (primes.filter (fun p => p^d < 512)).map (makeRow · d)

def ratio (r : PowerRow) : Q := q ((r.a+1)^r.m : Nat) (r.b^(r.d+1))

def minima : List (Nat × Nat × Nat) :=
  [(3,171,1),(4,128,1),(8,64,2),(16,32,4),(32,16,8),(64,8,16),(128,4,32),(256,2,64)]

def powerColumn (d : Nat) : Bool :=
  let rs := column d
  let expected := minima[d-1]?
  rs.any fun w =>
    some (w.b,w.a,w.m) == expected && rs.all (fun r =>
      (r.a-1)*r.b < 512 && 512 ≤ r.a*r.b && 1 ≤ ratio r &&
      (r.b == w.b || ratio w < ratio r) && q 4225 4096 ≤ ratio r)

def powerTable : Prop :=
  let ds := oneTo 8
  ds.map (fun d => (column d).length) = [97,8,4,2,2,1,1,1] ∧
  (ds.flatMap column).length = 116 ∧ ds.all powerColumn = true ∧
  (column 3).contains (makeRow 2 3) = true ∧ ratio (makeRow 2 3) = q 4225 4096 ∧
  2^9 = (512 : Nat)

def binaryEndpoint : Prop :=
  (makeRow 2 9).b = 512 ∧ (makeRow 2 9).m = 512/4 ∧
  q (2*512) 9 > 9*10 ∧ (2 : Nat)^(512/4) ≥ 512^10 ∧ q 1 2 > q 1 9 + q 1 10

def smallOrder : Prop :=
  let x : Nat := 24
  let b := 2^x
  let root : Nat := 4096
  root^2 = b ∧ 1+(x*(1+x) : Nat) - q (root-1) 6 = q (-163) 2 ∧ q 1 4 > q 2 x

def productAction : Prop :=
  let x : Nat := 24
  let b := 2^x
  let root : Nat := 4096
  let letters := 3*root
  let z := q 1 4
  root^2 = b ∧ q root 18 ≥ q x 2 + 4 ∧ 2^(x/2+2) ≥ letters ∧
  2^(b/(6*letters)) ≥ 4*letters ∧ q 1 4 > q 1 (x+8) ∧ (q 4 3)^2 < 2 ∧
  2*z*z/(1-z) = q 1 6 ∧ 2*z*z + q 1 6 < 1

end LiebPaper3.Tops
