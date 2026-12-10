module
public import LiebPaper3.Spec.Simplex

@[expose] public section
namespace LiebPaper3.Simplex

theorem five_endpoints : (vertices 5).all entry = true := by decide +kernel
theorem seven_endpoints : (vertices 7).all entry = true := by decide +kernel
theorem comparison_count :
    let vs := vertices 5 ++ vertices 7
    vs.length = 19 ∧ vs.countP (fun (n,k,_) => edgeSum n k == 0) = 3 := by decide +kernel

private theorem interpolate (e₄ e₅ s t : Q) :
    7 * sevenResidual e₄ e₅ s t (weight7 t) =
      (8-t)*sevenResidual e₄ e₅ s 1 (weight7 1) +
      (t-1)*sevenResidual e₄ e₅ s 8 (weight7 8) +
      (35/6804)*s*(t-1)*(8-t) := by
  unfold sevenResidual weight7
  rw [show q 1 14 = (1/14 : Q) by decide +kernel, show q 20 21 = (20/21 : Q) by decide +kernel]
  grind

private theorem frozen (e₄ e₅ s t : Q) :
    sevenResidual e₄ e₅ s t (weight7 8) - sevenResidual e₄ e₅ s 8 (weight7 8) =
      ((1-weight7 8)*(5/126)+weight7 8/42)*s*(t-8) := by
  unfold sevenResidual
  grind

/-- Concavity between 1 and 8, followed by monotonicity with the fixed weight. -/
theorem residual_for_all_p (e₄ e₅ s t : Q) (hs : 0 ≤ s) (ht : 1 ≤ t)
    (h₁ : s/100 ≤ sevenResidual e₄ e₅ s 1 (weight7 1))
    (h₈ : s/100 ≤ sevenResidual e₄ e₅ s 8 (weight7 8)) :
    s/100 ≤ sevenResidual e₄ e₅ s t (weight7 (min t 8)) := by
  by_cases h : t ≤ 8
  · rw [show min t 8 = t from ite_eq_left h]
    have a : 0 ≤ 8-t := (Rat.le_iff_sub_nonneg _ _).mp h
    have b : 0 ≤ t-1 := (Rat.le_iff_sub_nonneg _ _).mp ht
    have low := Rat.mul_nonneg a ((Rat.le_iff_sub_nonneg _ _).mp h₁)
    have high := Rat.mul_nonneg b ((Rat.le_iff_sub_nonneg _ _).mp h₈)
    have bend := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (show (0 : Q) ≤ 35/6804 by decide +kernel) hs) b) a
    have identity := interpolate e₄ e₅ s t
    grind
  · rw [show min t 8 = 8 from ite_eq_right h]
    have a : 0 ≤ t-8 := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt (Rat.not_le.mp h))
    have pos : (0 : Q) ≤ (1-weight7 8)*(5/126)+weight7 8/42 := by decide +kernel
    have diff := Rat.mul_nonneg (Rat.mul_nonneg pos hs) a
    rw [← frozen e₄ e₅ s t] at diff
    exact Rat.le_trans h₈ ((Rat.le_iff_sub_nonneg _ _).mpr diff)

theorem seven_all_p (k : Nat) (hk : k ∈ oneTo 7) (p : Q) (hp : 1 ≤ p) :
    edgeSum 7 k/100 ≤ weightedVertex k p := by
  have bounds : (oneTo 7).all (fun k =>
      0 ≤ edgeSum 7 k && edgeSum 7 k/100 ≤ remainder 7 k 1 &&
        edgeSum 7 k/100 ≤ remainder 7 k 8) = true := by decide +kernel
  have h := List.all_eq_true.mp bounds k hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact residual_for_all_p _ _ _ _ h.1.1 hp h.1.2 h.2

end LiebPaper3.Simplex
