module
public import LiebPaper3.SpecGate
public import LiebPaper3.MatchingCertificates
public import LiebPaper3.SimplexCertificates
public import LiebPaper3.AffinePrimes
public import LiebPaper3.WreathCertificates
public import LiebPaper3.Counterexamples

@[expose] public section
namespace LiebPaper3.Audit
open SpecGate

/-! Each boundary lock equates the proposition itself with its expansion.
The proof of the conjunction below supplies the evidence independently. -/

theorem matching_spec_rfl : MatchingStatement =
    (Matching.inventory 5 = true ∧ Matching.inventory 7 = true ∧
  [5,7].all (fun p => [4,5].all (Matching.incidence p)) = true ∧ Matching.averaging ∧
  (∀ t : Q, q 2 35 + q 4 5 * weight7 t = (t+4)/27) ∧
  (∀ x : Q, x^3-12*x+16 = (x-2)^2*(x+4))) := rfl

theorem simplex_spec_rfl : SimplexStatement =
    ((Simplex.vertices 5).all Simplex.entry = true ∧ (Simplex.vertices 7).all Simplex.entry = true ∧
  (let vs := Simplex.vertices 5 ++ Simplex.vertices 7
   vs.length = 19 ∧ vs.countP (fun (n,k,_) => Simplex.edgeSum n k == 0) = 3) ∧
  (∀ k ∈ oneTo 7, ∀ p : Q, 1 ≤ p → Simplex.edgeSum 7 k/100 ≤ Simplex.weightedVertex k p)) := rfl

theorem affine_spec_rfl : AffineStatement =
    (Affine.medium 11 109 = true ∧ Affine.medium 13 155 = true ∧
  Affine.medium 17 271 = true ∧ Affine.medium 19 341 = true ∧ Affine.rowConstants ∧
  Affine.primeTest 23 = true ∧ Affine.primeTest 29 = true ∧ Affine.primeTest 31 = true ∧
  q 1 6 > q 1 31 + q 1 30 ∧
  (∀ p : Nat, 11 ≤ p → q 5 2 ≤ q (p-1) 4 ∧ q p (p-1) ≤ q 11 10) ∧
  (∀ p : Nat, 31 ≤ p → p*(p-1) ≤ 2^((p+1)/3))) := rfl

theorem cubic_spec_rfl : CubicStatement =
    ((∀ x y z r : Q, Cubic.determinantIdentity x y z r) ∧
  (∀ x y z r : Q, Cubic.negativeFactor x y z r) ∧
  (∀ h : Q, h ≠ 0 → Cubic.rationalization h) ∧ Cubic.rankBounds ∧
  (∀ x y z : Q, Cubic.squareSplit x y z) ∧ Cubic.SourceCellStatement) := rfl

theorem tops_spec_rfl : TopsStatement =
    (Tops.powerTable ∧ Tops.binaryEndpoint ∧ Tops.smallOrder ∧ Tops.productAction) := rfl

theorem wreath_spec_rfl : WreathStatement =
    ((let bs := List.range' 2 7
   bs.map (fun b => (List.range (b/2+1)).map (fun k => Wreath.labelled b (List.range b) k)) =
     Wreath.printedRows) ∧
  (List.range' 2 7).map Wreath.row = Wreath.printedRows ∧
  (List.range' 2 7).all Wreath.coefficientBounds = true ∧ Wreath.namedWalls ∧ Wreath.rankTwo ∧
  (∀ s h : Q, Wreath.quadraticIdentity s h)) := rfl

theorem super_wick_spec_rfl : SuperWickStatement =
    (Obstructions.quadraticData ∧ (∀ z : Q, Obstructions.gramPermanent Obstructions.baseForms z =
      6+10*z+6*z^2+18*z^3) ∧ Obstructions.quadraticGap ∧
  (List.range' 2 7).all Obstructions.higher = true) := rfl

theorem tetrahedral_spec_rfl : TetrahedralStatement =
    (Obstructions.tetrahedral) := rfl

theorem bundle_spec_rfl : MainCertificateStatement =
    (MatchingStatement ∧ SimplexStatement ∧ AffineStatement ∧ CubicStatement ∧
  TopsStatement ∧ WreathStatement ∧ SuperWickStatement ∧ TetrahedralStatement) := rfl

theorem matching_tables_spec_rfl :
    (Matching.weightTable 5, Matching.weightTable 7, Matching.sevenCounts) =
    ([(1,5),(q 7 5,10)], [(q 1 3,21),(q 23 63,42),(q 4 9,42)],
     [([1,2,2,2],7,3,1),([1,6],14,9,2),([7],6,14,7),([1,3,3],14,9,0)]) := rfl

theorem spectral_tables_spec_rfl :
    (Simplex.ratiosFive, Simplex.ratiosSevenOne, Simplex.ratiosSevenEight) =
    ([q 67 35,q 1 30,q 17 210,q 411 4480],
     [q 6383 6804,q 7327 34020,q 1033 6804,q 29821 217728,q 558659 4252500,q 2249 17496],
     [q 761 567,q 286 2835,q 25 378,q 365 5184,q 26072 354375,q 380 5103]) := rfl

theorem power_minima_spec_rfl : Tops.minima =
    [(3,171,1),(4,128,1),(8,64,2),(16,32,4),(32,16,8),(64,8,16),(128,4,32),(256,2,64)] := rfl

theorem wreath_rows_spec_rfl : Wreath.printedRows =
    [[1,1],[1,5],[1,14,9],[1,30,89],[1,55,439,225],
     [1,91,1519,3429],[1,140,4214,24940,11025]] := rfl

theorem fock_forms_spec_rfl : Obstructions.baseForms =
    [[(2,0,1),(1,1,1)],[(0,2,1),(1,1,1)],[(1,1,-1)]] := rfl

section
open Matching

theorem inventory_definition_spec_rfl (p : Nat) :
    Matching.inventory p =
      (let rs := rows p
       let ps := matchings 2 (edges p)
       let ws := ps.map (charge rs)
       let total := (rs.map fun r => q 1 (2 ^ matchingNumber r.cycles - 1)).sum
       let actions := (affineGroup p).map fun g => (List.range p).map (act p g)
       actions.eraseDups.length == p*(p-1) && actions.all (fun g => sortNat g == List.range p) &&
         rs.length == p*(p-1)-1 && cycleInventory p rs && rs.all (validRow p) &&
         ps.length == 3 * choose p 4 && ps.length == (if p == 5 then 15 else 105) &&
         (weightTable p).all (fun (w,n) => ws.count w == n) &&
         ws.all (fun w => 0 < w) &&
         total == (if p == 5 then q 19 3 else q 14 3 + q 27 7) && 1 < total) := rfl

theorem valid_row_definition_spec_rfl (p : Nat) (r : Row) :
    Matching.validRow p r =
      (uniform r.moved r.pairs &&
       (if p == 5 then r.triples.isEmpty else
         sevenCounts.any (fun (cs, _, n₂, n₃) =>
           r.cycles == cs && r.pairs.length == n₂ && r.triples.length == n₃) &&
         (if r.triples.isEmpty then r.cycles == [1,3,3] else uniform r.moved r.triples))) := rfl

theorem incidence_definition_spec_rfl (p k : Nat) :
    Matching.incidence p k =
      (let sets := (subsets k (List.range p)).map mask
       (matchings 2 (edges p)).all (fun pair =>
         let support := pair.foldl (· ||| ·) 0
         sets.countP (fun s => s &&& support == support) == choose (p-4) (k-4)) &&
       (edges p).all (fun e =>
         sets.countP (fun s => s &&& e == e) == choose (p-2) (k-2) &&
         sets.countP (fun s => s &&& e == 0) == choose (p-2) k)) := rfl

theorem charge_definition_spec_rfl (rs : List Row) (pair : List Nat) :
    Matching.charge rs pair =
      ((rs.filterMap fun r =>
         if pair.all r.moved.contains then some (q 1 r.pairs.length) else none).sum) := rfl

end

section
open Simplex

theorem entry_definition_spec_rfl (v : Nat × Nat × Nat) :
    Simplex.entry v =
      (let (n,k,t) := v
       let xs := eigenvalues n k
       let ds := xs.map (2 - ·)
       let s := edgeSum n k
       let h := remainder n k t
       let table := if n == 5 then ratiosFive else if t == 1 then ratiosSevenOne else ratiosSevenEight
       s == (choose n 2 : Q) - elementary 2 xs &&
         [4,5].all (fun j => minor n k j == elementary j ds) && s/100 ≤ h &&
         (if k == n then s == 0 && h == 0 else
           0 < s && table[k-1]? == some (h/s) && q 1 100 < h/s)) := rfl

theorem minor_definition_spec_rfl (n k j : Nat) :
    Simplex.minor n k j =
      (((List.range (j+1)).map fun i =>
         ((choose k i * choose (n-k) (j-i) : Nat) : Q) *
           (2 - q n k)^i * (2 : Q)^(j-i)).sum) := rfl

end

section
open Affine

theorem medium_definition_spec_rfl (p count : Nat) :
    Affine.medium p count =
      (let group := affineGroup p
       let gs := nonidentity p
       let keys := group.map fun g => act p g 0 * p + act p g 1
       let wanted := (List.range p).flatMap fun i => ((List.range p).erase i).map (i*p+·)
       group.length == count+1 && gs.length == count && keys.length == wanted.length &&
         bits keys == bits wanted && gs.all (fun g =>
           let cs := cycleType p (act p g)
           let nontrivial := cs.filter (1 < ·)
           cs.sum == p && p - cs.count 1 ≥ 10 && matchingNumber cs ≥ 4 &&
             nontrivial.eraseDups.length == 1) &&
         (List.range p).all (twoPoint p) && q 5 2 ≤ q (p-1) 4 && q p (p-1) ≤ q 11 10) := rfl

theorem two_point_definition_spec_rfl (p j : Nat) :
    Affine.twoPoint p j =
      (let verts := List.range p
       let actual := (affineGroup p).filterMap fun g =>
         let i := act p g j
         if i == j then none else some (i*p + act p g i)
       let allowed := (verts.erase j).flatMap fun i => (verts.erase i).map (i*p + ·)
       actual.length == (p-1)^2 && actual.length == allowed.length && bits actual == bits allowed) := rfl

theorem prime_test_definition_spec_rfl (p : Nat) :
    Affine.primeTest p =
      (let ms := (nonidentity p).map fun g => matchingNumber (cycleType p (act p g))
       let charge := ((oneTo (p/2)).map fun m => q (ms.count m) (2^m-1)).sum
       ms.length == p*(p-1)-1 && ms.all (fun m => 10 ≤ m && m ≤ p/2) &&
         (p != 23 || ms.contains 10) && 2^10 ≥ p*(p-1) && charge ≤ 1) := rfl

theorem row_constants_definition_spec_rfl :
    Affine.rowConstants =
      ((oneTo 4).all (fun j => (5-j)*choose 4 j > 0) = true ∧
       (q 4 3)^4 > 3 ∧ q 341 (3^5) = q 341 243 ∧ q 341 243 < 2 ∧ factorialTail = q 11 96 ∧
       (q 1 2)^5 < (q 3 16)^2 ∧
       (let b := 1 + q 3 16 + factorialTail; b = q 125 96 ∧ b^2 < q 20 11) ∧
       (List.range' 2 17).all endpoint = true) := rfl

end

section
open Cubic

theorem determinant_identity_definition_spec_rfl (x y z r : Q) :
    Cubic.determinantIdentity x y z r =
      (let s := x+y+z
       let pairs := x*y+x*z+y*z
       (s+3*r)^2 - 3*(x*y*z-r^2) - (s^2-3*pairs) = 3*(pairs-x*y*z+2*s*r+4*r^2)) := rfl

theorem square_split_definition_spec_rfl (x y z : Q) :
    Cubic.squareSplit x y z =
      ((3/4 : Q)*(1+3*x^2) + (1/4 : Q)*(1+4*y^2)*(1+4*z^2) -
         (1+x^2+y^2+z^2+2*x*y*z) = (2*y*z-x/2)^2+x^2) := rfl

end

section
open Tops

theorem power_column_definition_spec_rfl (d : Nat) :
    Tops.powerColumn d =
      (let rs := column d
       let expected := minima[d-1]?
       rs.any fun w =>
         some (w.b,w.a,w.m) == expected && rs.all (fun r =>
           (r.a-1)*r.b < 512 && 512 ≤ r.a*r.b && 1 ≤ ratio r &&
           (r.b == w.b || ratio w < ratio r) && q 4225 4096 ≤ ratio r)) := rfl

theorem power_table_definition_spec_rfl :
    Tops.powerTable =
      (let ds := oneTo 8
       ds.map (fun d => (column d).length) = [97,8,4,2,2,1,1,1] ∧
       (ds.flatMap column).length = 116 ∧ ds.all powerColumn = true ∧
       (column 3).contains (makeRow 2 3) = true ∧ ratio (makeRow 2 3) = q 4225 4096 ∧
       2^9 = (512 : Nat)) := rfl

theorem small_order_definition_spec_rfl :
    Tops.smallOrder =
      (let x : Nat := 24
       let b := 2^x
       let root : Nat := 4096
       root^2 = b ∧ 1+(x*(1+x) : Nat) - q (root-1) 6 = q (-163) 2 ∧ q 1 4 > q 2 x) := rfl

theorem product_action_definition_spec_rfl :
    Tops.productAction =
      (let x : Nat := 24
       let b := 2^x
       let root : Nat := 4096
       let letters := 3*root
       let z := q 1 4
       root^2 = b ∧ q root 18 ≥ q x 2 + 4 ∧ 2^(x/2+2) ≥ letters ∧
       2^(b/(6*letters)) ≥ 4*letters ∧ q 1 4 > q 1 (x+8) ∧ (q 4 3)^2 < 2 ∧
       2*z*z/(1-z) = q 1 6 ∧ 2*z*z + q 1 6 < 1) := rfl

end

section
open Wreath

theorem coefficient_bounds_definition_spec_rfl (b : Nat) :
    Wreath.coefficientBounds b =
      (let m := b/2
       let ns := row b
       let first := choose b 2 + 2*choose b 3
       ns.sum == factorial b && ns[1]? == some first && (first : Q) == (m : Q)*wall b &&
         (oneTo m).all (fun k =>
           let denom := 2^k * factorial k * factorial (b-2*k)
           let exactPairs := choose m k * ((List.range k).map (fun j => c b-2*j)).prod
           let finer := (choose m k : Q) * (q (c b*(2*b-k)) 3)^k
           factorial b == denom*exactPairs && ((recurrence b b k : Nat) : Q) ≤ finer &&
             finer ≤ (choose m k : Q)*(wall b)^k)) := rfl

theorem rank_two_definition_spec_rfl :
    Wreath.rankTwo =
      (let e := q 11 4
       (((List.range 4).map (fun j => q 1 (factorial j))).sum + q 5 96 < e) ∧
       q (factorial 15) (2^7*factorial 7) = 2027025 ∧ (2027025 : Q) > e^14 ∧
       ((2*7+3 : Nat) : Q) > e^2 ∧ q (2*7+2) 3 > e) := rfl

end

section
open Obstructions

theorem higher_definition_spec_rfl (a : Nat) :
    Obstructions.higher a =
      (let fs := lifted a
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
         fock (e₃ fs) (e₃ fs) == (d : Int) && 0 < t && 0 < lower && lower ≤ diff) := rfl

theorem quadratic_gap_definition_spec_rfl :
    Obstructions.quadraticGap =
      (let n : Nat := 10^6
       let t := q 1 10
       let μ := moments n 6 90
       let diff := gramPermanent baseForms (t^2) -
         (μ.2 + (fock baseForms.flatten baseForms.flatten : Q)*t^2*μ.1 +
           (fock (e₃ baseForms) (e₃ baseForms) : Q)*t^6)
       let formula := 6*t^4 - 222*t^6 - (36+20*t^2)/(n : Q) - q 48 (n*n)
       μ.1 = 2+q 4 n ∧ μ.2 = 6+q 36 n+q 48 (n*n) ∧ diff = formula ∧
         formula = q 21362497 62500000000 ∧ 0 < diff) := rfl

theorem tetrahedral_definition_spec_rfl :
    Obstructions.tetrahedral =
      (let ps := permutations (List.range 4)
       let even := ps.filter evenPerm
       let types := even.map tetraCycles
       let p := q (factorial 4 + 8*factorial 1*factorial 3) 27
       let u := 1+q (types.count [2,2]) 9
       let triangleSquare := q ((types.count [1,3])^2 : Nat) 27
       q (1+4-2) 9 = q 1 3 ∧ ps.length = 24 ∧ even.length = 12 ∧
       types.count [1,1,1,1] = 1 ∧ types.count [2,2] = 3 ∧ types.count [1,3] = 8 ∧
       tetraSum ps false false = [p,0,0,0] ∧ tetraSum ps true false = [0,0,0,0] ∧
       tetraSum even false false = [u,0,0,0] ∧ tetraSum even false true = [u,0,q 8 3,0] ∧
       p = q 8 3 ∧ u = q 4 3 ∧ triangleSquare = q 64 27 ∧ p > u ∧ (p-u)^2 < triangleSquare) := rfl

end

theorem verified_bundle : MainCertificateStatement :=
  ⟨⟨Matching.five_inventory, Matching.seven_inventory, Matching.principal_incidences,
   Matching.averaging_constants, Matching.coefficient, Matching.tangent⟩,
   ⟨Simplex.five_endpoints, Simplex.seven_endpoints, Simplex.comparison_count, Simplex.seven_all_p⟩,
   ⟨Affine.eleven, Affine.thirteen, Affine.seventeen, Affine.nineteen, Affine.factorial_endpoints,
   Affine.twenty_three, Affine.twenty_nine, Affine.thirty_one, Affine.slope_bound,
   Affine.row_parameters, Affine.large_order_bound⟩,
   ⟨Cubic.determinant, Cubic.negative_factor, Cubic.rationalize, Cubic.rank_constants,
   Cubic.square_split, Cubic.source_cells⟩,
   ⟨Tops.solvable_powers, Tops.binary_threshold, Tops.small_order_alternative, Tops.product_alternative⟩,
   ⟨Wreath.labelled_counts, Wreath.recurrence_counts, Wreath.quadratic_wall, Wreath.examples,
   Wreath.rank_two, Wreath.quadratic_identity⟩,
   ⟨Obstructions.fock_data, Obstructions.gram_polynomial, Obstructions.super_wick_gap, Obstructions.higher_degree_witnesses⟩,
   Obstructions.tetrahedral_gap⟩

end LiebPaper3.Audit

#print axioms LiebPaper3.Q.denominator_positive
#print axioms LiebPaper3.Q.le_cross
#print axioms LiebPaper3.Q.lt_cross
#print axioms LiebPaper3.Q.eq_cross
#print axioms LiebPaper3.Q.fraction_le
#print axioms LiebPaper3.Q.add_associative
#print axioms LiebPaper3.Q.mul_distributes
#print axioms LiebPaper3.Q.div_cancels
#print axioms LiebPaper3.factorial_succ
#print axioms LiebPaper3.choose_zero

#print axioms LiebPaper3.Matching.five_inventory
#print axioms LiebPaper3.Matching.seven_inventory
#print axioms LiebPaper3.Matching.principal_incidences
#print axioms LiebPaper3.Matching.averaging_constants
#print axioms LiebPaper3.Matching.coefficient
#print axioms LiebPaper3.Matching.tangent

#print axioms LiebPaper3.Simplex.five_endpoints
#print axioms LiebPaper3.Simplex.seven_endpoints
#print axioms LiebPaper3.Simplex.comparison_count
#print axioms LiebPaper3.Simplex.residual_for_all_p
#print axioms LiebPaper3.Simplex.seven_all_p

#print axioms LiebPaper3.Affine.eleven
#print axioms LiebPaper3.Affine.thirteen
#print axioms LiebPaper3.Affine.seventeen
#print axioms LiebPaper3.Affine.nineteen
#print axioms LiebPaper3.Affine.factorial_endpoints
#print axioms LiebPaper3.Affine.twenty_three
#print axioms LiebPaper3.Affine.twenty_nine
#print axioms LiebPaper3.Affine.thirty_one
#print axioms LiebPaper3.Affine.slope_bound
#print axioms LiebPaper3.Affine.row_parameters
#print axioms LiebPaper3.Affine.large_order_bound

#print axioms LiebPaper3.Cubic.determinant
#print axioms LiebPaper3.Cubic.negative_factor
#print axioms LiebPaper3.Cubic.rationalize
#print axioms LiebPaper3.Cubic.rank_constants
#print axioms LiebPaper3.Cubic.square_split
#print axioms LiebPaper3.Cubic.source_cells
#print axioms LiebPaper3.Tops.solvable_powers
#print axioms LiebPaper3.Tops.binary_threshold
#print axioms LiebPaper3.Tops.small_order_alternative
#print axioms LiebPaper3.Tops.product_alternative
#print axioms LiebPaper3.Wreath.labelled_eq_weighted
#print axioms LiebPaper3.Wreath.labelled_counts
#print axioms LiebPaper3.Wreath.recurrence_counts
#print axioms LiebPaper3.Wreath.quadratic_wall
#print axioms LiebPaper3.Wreath.examples
#print axioms LiebPaper3.Wreath.rank_two
#print axioms LiebPaper3.Wreath.quadratic_identity

#print axioms LiebPaper3.Obstructions.fock_data
#print axioms LiebPaper3.Obstructions.gram_polynomial
#print axioms LiebPaper3.Obstructions.super_wick_gap
#print axioms LiebPaper3.Obstructions.higher_degree_witnesses
#print axioms LiebPaper3.Obstructions.tetrahedral_gap

#print axioms LiebPaper3.Audit.matching_spec_rfl
#print axioms LiebPaper3.Audit.simplex_spec_rfl
#print axioms LiebPaper3.Audit.affine_spec_rfl
#print axioms LiebPaper3.Audit.cubic_spec_rfl
#print axioms LiebPaper3.Audit.tops_spec_rfl
#print axioms LiebPaper3.Audit.wreath_spec_rfl
#print axioms LiebPaper3.Audit.super_wick_spec_rfl
#print axioms LiebPaper3.Audit.tetrahedral_spec_rfl
#print axioms LiebPaper3.Audit.bundle_spec_rfl
#print axioms LiebPaper3.Audit.matching_tables_spec_rfl
#print axioms LiebPaper3.Audit.spectral_tables_spec_rfl
#print axioms LiebPaper3.Audit.power_minima_spec_rfl
#print axioms LiebPaper3.Audit.wreath_rows_spec_rfl
#print axioms LiebPaper3.Audit.fock_forms_spec_rfl
#print axioms LiebPaper3.Audit.verified_bundle

#print axioms LiebPaper3.Audit.inventory_definition_spec_rfl
#print axioms LiebPaper3.Audit.valid_row_definition_spec_rfl
#print axioms LiebPaper3.Audit.incidence_definition_spec_rfl
#print axioms LiebPaper3.Audit.charge_definition_spec_rfl
#print axioms LiebPaper3.Audit.entry_definition_spec_rfl
#print axioms LiebPaper3.Audit.minor_definition_spec_rfl
#print axioms LiebPaper3.Audit.medium_definition_spec_rfl
#print axioms LiebPaper3.Audit.two_point_definition_spec_rfl
#print axioms LiebPaper3.Audit.prime_test_definition_spec_rfl
#print axioms LiebPaper3.Audit.row_constants_definition_spec_rfl
#print axioms LiebPaper3.Audit.determinant_identity_definition_spec_rfl
#print axioms LiebPaper3.Audit.square_split_definition_spec_rfl
#print axioms LiebPaper3.Audit.power_column_definition_spec_rfl
#print axioms LiebPaper3.Audit.power_table_definition_spec_rfl
#print axioms LiebPaper3.Audit.small_order_definition_spec_rfl
#print axioms LiebPaper3.Audit.product_action_definition_spec_rfl
#print axioms LiebPaper3.Audit.coefficient_bounds_definition_spec_rfl
#print axioms LiebPaper3.Audit.rank_two_definition_spec_rfl
#print axioms LiebPaper3.Audit.higher_definition_spec_rfl
#print axioms LiebPaper3.Audit.quadratic_gap_definition_spec_rfl
#print axioms LiebPaper3.Audit.tetrahedral_definition_spec_rfl
