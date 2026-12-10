module
public import LiebPaper3.Spec.Cubic
public import LiebPaper3.Spec.Tops
public import LiebPaper3.Spec.Wreath

@[expose] public section
namespace LiebPaper3.Cubic

theorem determinant (x y z r : Q) : determinantIdentity x y z r := by
  unfold determinantIdentity
  grind

theorem negative_factor (x y z r : Q) : negativeFactor x y z r := by
  unfold negativeFactor
  grind

theorem rationalize (h : Q) (hh : h ≠ 0) : rationalization h := by
  unfold rationalization
  grind

theorem rank_constants : rankBounds := by unfold rankBounds; decide +kernel
theorem square_split (x y z : Q) : squareSplit x y z := by unfold squareSplit; grind

theorem source_cells : SourceCellStatement := by
  intro K mul one assoc unitLeft a τ π α β
  simp only [orbitEntry, blockEntry, crossEntry, point,
    show List.range 9 = [0,1,2,3,4,5,6,7,8] by decide,
    show List.range 3 = [0,1,2] by decide,
    List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, assoc, unitLeft]

end LiebPaper3.Cubic

namespace LiebPaper3.Tops

theorem solvable_powers : powerTable := by unfold powerTable; decide +kernel
theorem binary_threshold : binaryEndpoint := by unfold binaryEndpoint; decide +kernel
theorem small_order_alternative : smallOrder := by unfold smallOrder; decide +kernel
theorem product_alternative : productAction := by unfold productAction; decide +kernel

end LiebPaper3.Tops

namespace LiebPaper3.Wreath

private theorem perm_length (xs ys : List Nat) (hy : ys ∈ permutations xs) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [permutations] at hy; simp [hy]
  | cons x xs ih =>
    obtain ⟨p, hp, hin⟩ := List.mem_flatMap.mp hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hin
    have bound : i ≤ p.length := by have := List.mem_range.mp hi; omega
    rw [List.length_insertIdx_of_le_length bound, ih _ hp, List.length_cons]

private theorem sum_constant {α : Type} (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).sum = xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem perm_count (xs : List Nat) : (permutations xs).length = factorial xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [permutations, List.length_flatMap]
    have sizes := List.map_congr_left (l := permutations xs)
      (f := fun (p : List Nat) => ((List.range (p.length+1)).map (p.insertIdx · x)).length)
      (g := fun _ => xs.length+1) (fun p h => by simp [perm_length xs p h])
    rw [sizes]
    rw [sum_constant, ih, List.length_cons, factorial, Nat.mul_comm]

/-- The cycle-order compression agrees with explicit labelled permutation
enumeration for every pool of letters, every target and every recursion depth. -/
theorem labelled_eq_weighted (fuel : Nat) (xs : List Nat) (k : Nat) :
    labelled fuel xs k = weighted fuel xs k := by
  induction fuel generalizing xs k with
  | zero => cases xs <;> rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      unfold labelled weighted
      congr 1
      apply List.map_congr_left
      rintro ⟨ys,zs⟩ _
      dsimp only [List.length_cons]
      rw [List.map_congr_left (l := permutations ys) (f := fun tail =>
          if (tail.length+1)/2 ≤ k then labelled fuel zs (k-(tail.length+1)/2) else 0)
        (g := fun _ =>
          if (ys.length+1)/2 ≤ k then weighted fuel zs (k-(ys.length+1)/2) else 0)
        (fun p h => by simp [perm_length ys p h, ih])]
      rw [sum_constant, perm_count]

theorem labelled_counts :
    (List.range' 2 7).map (fun b => (List.range (b/2+1)).map (fun k => labelled b (List.range b) k)) =
      printedRows := by
  simp only [labelled_eq_weighted]
  decide +kernel

theorem recurrence_counts : (List.range' 2 7).map row = printedRows := by decide +kernel
theorem quadratic_wall : (List.range' 2 7).all coefficientBounds = true := by decide +kernel
theorem examples : namedWalls := by unfold namedWalls; decide +kernel
theorem rank_two : rankTwo := by unfold rankTwo; decide +kernel
theorem quadratic_identity (s h : Q) : quadraticIdentity s h := by unfold quadraticIdentity; grind

end LiebPaper3.Wreath
