module
public import LiebPaper3.Spec.Matching
public import LiebPaper3.Spec.Simplex
public import LiebPaper3.Spec.Affine
public import LiebPaper3.Spec.Cubic
public import LiebPaper3.Spec.Tops
public import LiebPaper3.Spec.Wreath
public import LiebPaper3.Spec.Obstructions

@[expose] public section
namespace LiebPaper3.SpecGate

/-! The imports contain the finite domains, arithmetic and comparison predicates.
In expressions of the form `xs.all predicate = true`, every member of the
displayed list must satisfy the predicate. Each domain is constructed from the
labels or integer ranges in the paper. -/

/-- Proposition 6.1, labelled edge charges and principal-block coefficients. -/
def MatchingStatement : Prop :=
  Matching.inventory 5 = true ∧ Matching.inventory 7 = true ∧
  [5,7].all (fun p => [4,5].all (Matching.incidence p)) = true ∧ Matching.averaging ∧
  (∀ t : Q, q 2 35 + q 4 5 * weight7 t = (t+4)/27) ∧
  (∀ x : Q, x^3-12*x+16 = (x-2)^2*(x+4))

/-- Table 1 of Proposition 6.1, including the three zero endpoints and the P interval. -/
def SimplexStatement : Prop :=
  (Simplex.vertices 5).all Simplex.entry = true ∧ (Simplex.vertices 7).all Simplex.entry = true ∧
  (let vs := Simplex.vertices 5 ++ Simplex.vertices 7
   vs.length = 19 ∧ vs.countP (fun (n,k,_) => Simplex.edgeSum n k == 0) = 3) ∧
  (∀ k ∈ oneTo 7, ∀ p : Q, 1 ≤ p → Simplex.edgeSum 7 k/100 ≤ Simplex.weightedVertex k p)

/-- Proposition 5.1 and Lemma 5.2, affine neighbor triples, factorial endpoints and order bounds. -/
def AffineStatement : Prop :=
  Affine.medium 11 109 = true ∧ Affine.medium 13 155 = true ∧
  Affine.medium 17 271 = true ∧ Affine.medium 19 341 = true ∧ Affine.rowConstants ∧
  Affine.primeTest 23 = true ∧ Affine.primeTest 29 = true ∧ Affine.primeTest 31 = true ∧
  q 1 6 > q 1 31 + q 1 30 ∧
  (∀ p : Nat, 11 ≤ p → q 5 2 ≤ q (p-1) 4 ∧ q p (p-1) ≤ q 11 10) ∧
  (∀ p : Nat, 31 ≤ p → p*(p-1) ≤ 2^((p+1)/3))

/-- Lemma 4.1 and Proposition 4.2, the Hermitian determinant and source-cell product. -/
def CubicStatement : Prop :=
  (∀ x y z r : Q, Cubic.determinantIdentity x y z r) ∧
  (∀ x y z r : Q, Cubic.negativeFactor x y z r) ∧
  (∀ h : Q, h ≠ 0 → Cubic.rationalization h) ∧ Cubic.rankBounds ∧
  (∀ x y z : Q, Cubic.squareSplit x y z) ∧ Cubic.SourceCellStatement

/-- Theorems 2 and 3, Table 2, the binary endpoint and both primitive alternatives. -/
def TopsStatement : Prop :=
  Tops.powerTable ∧ Tops.binaryEndpoint ∧ Tops.smallOrder ∧ Tops.productAction

/-- Lemma 8.2 and Theorem 4, all labelled counts through degree eight and the rank-two wall. -/
def WreathStatement : Prop :=
  (let bs := List.range' 2 7
   bs.map (fun b => (List.range (b/2+1)).map (fun k => Wreath.labelled b (List.range b) k)) =
     Wreath.printedRows) ∧
  (List.range' 2 7).map Wreath.row = Wreath.printedRows ∧
  (List.range' 2 7).all Wreath.coefficientBounds = true ∧ Wreath.namedWalls ∧ Wreath.rankTwo ∧
  (∀ s h : Q, Wreath.quadraticIdentity s h)

/-- Proposition 9.1, the exact positive gap and the seven explicit lifted witnesses. -/
def SuperWickStatement : Prop :=
  Obstructions.quadraticData ∧ (∀ z : Q, Obstructions.gramPermanent Obstructions.baseForms z =
    6+10*z+6*z^2+18*z^3) ∧ Obstructions.quadraticGap ∧
  (List.range' 2 7).all Obstructions.higher = true

/-- Section 6, the four-point boundary for the absolute A₄ sum. -/
def TetrahedralStatement : Prop :=
  Obstructions.tetrahedral

def MainCertificateStatement : Prop :=
  MatchingStatement ∧ SimplexStatement ∧ AffineStatement ∧ CubicStatement ∧
  TopsStatement ∧ WreathStatement ∧ SuperWickStatement ∧ TetrahedralStatement

end LiebPaper3.SpecGate
