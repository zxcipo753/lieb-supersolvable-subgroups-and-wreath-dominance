module
public import LiebPaper3.Finite

@[expose] public section
namespace LiebPaper3.Cubic

def determinantIdentity (x y z r : Q) : Prop :=
  let s := x+y+z
  let pairs := x*y+x*z+y*z
  (s+3*r)^2 - 3*(x*y*z-r^2) - (s^2-3*pairs) = 3*(pairs-x*y*z+2*s*r+4*r^2)

def negativeFactor (x y z r : Q) : Prop :=
  let s := x+y+z
  x*y+x*z+y*z-x*y*z-2*s*r+4*r^2 = (x-2*r)*(y+z-2*r)+(1-x)*y*z

def rationalization (h : Q) : Prop :=
  let lam := h*(h+2)/72
  1+72*lam = (h+1)^2 ∧ lam/h = (h+2)/72

def rankBounds : Prop :=
  [1,2,3].all (fun (r : Int) =>
    (18-r)^2-r*(r+72) == 108*(3-r) && 0 ≤ 108*(3-r)) = true ∧
  q (3*(5+1)) 72 = q 1 4 ∧ (5 : Nat)^2 = 1+72/3 ∧
  6*12 = (72 : Nat) ∧ q 1 4 * 12 = 3 ∧ (factorial 3)^4 = 1296

def squareSplit (x y z : Q) : Prop :=
  (3/4 : Q)*(1+3*x^2) + (1/4 : Q)*(1+4*y^2)*(1+4*z^2) -
    (1+x^2+y^2+z^2+2*x*y*z) = (2*y*z-x/2)^2+x^2

/-- Entries of the nine-point orbit Gram in the source-cell convention. -/
abbrev CellAction := Nat → Nat
abbrev Within := Nat → Nat → Nat
def point (τ : CellAction) (α : Within) (i : Nat) := 3 * τ (i/3) + α (i/3) (i%3)

def orbitEntry {K : Type} (mul : K → K → K) (one : K) (a : Nat → Nat → K)
    (τ π : CellAction) (α β : Within) :=
  ((List.range 9).map fun i => a (point τ α i) (point π β i)).foldr mul one

def crossEntry {K : Type} (mul : K → K → K) (one : K) (a : Nat → Nat → K)
    (i j : Nat) (α β : Nat → Nat) :=
  ((List.range 3).map fun m => a (3*i+α m) (3*j+β m)).foldr mul one

def blockEntry {K : Type} (mul : K → K → K) (one : K) (a : Nat → Nat → K)
    (τ π : CellAction) (α β : Within) :=
  ((List.range 3).map fun i => crossEntry mul one a (τ i) (π i) (α i) (β i)).foldr mul one

def SourceCellStatement : Prop :=
  ∀ (K : Type) (mul : K → K → K) (one : K),
    (∀ u v w, mul (mul u v) w = mul u (mul v w)) → (∀ u, mul one u = u) →
    ∀ a τ π α β, orbitEntry mul one a τ π α β = blockEntry mul one a τ π α β

end LiebPaper3.Cubic
