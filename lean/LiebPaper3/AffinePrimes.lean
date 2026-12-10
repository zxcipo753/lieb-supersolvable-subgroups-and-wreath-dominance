module
public import LiebPaper3.Spec.Affine

@[expose] public section
namespace LiebPaper3.Affine

theorem eleven : medium 11 109 = true := by decide +kernel
theorem thirteen : medium 13 155 = true := by decide +kernel
theorem seventeen : medium 17 271 = true := by decide +kernel
theorem nineteen : medium 19 341 = true := by decide +kernel
theorem factorial_endpoints : rowConstants := by unfold rowConstants; decide +kernel

theorem twenty_three : primeTest 23 = true := by decide +kernel
theorem twenty_nine : primeTest 29 = true := by decide +kernel
theorem thirty_one : primeTest 31 = true := by decide +kernel
theorem slope_bound : q 1 6 > q 1 31 + q 1 30 := by decide +kernel

/-- The common row parameters are valid at every larger degree. -/
theorem row_parameters (p : Nat) (hp : 11 ≤ p) :
    q 5 2 ≤ q (p-1) 4 ∧ q p (p-1) ≤ q 11 10 := by
  have hd : 0 < p-1 := by omega
  constructor
  · rw [Q.fraction_le _ _ _ _ (by decide) (by decide)]
    omega
  · rw [Q.fraction_le _ _ _ _ hd (by decide)]
    omega

/-- Tripling the induction step keeps the exponent integral. -/
private theorem order_from_31 : (n : Nat) → (n+31)*(n+30) ≤ 2^((n+32)/3)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n+3 => by
    have grow : (n+34)*(n+33) ≤ (n+31)*(n+30)*2 := by
      have id : (n+31)*(n+30)*2 = (n+34)*(n+33) + (n*n+55*n+738) := by grind
      rw [id]
      omega
    have shift : (n+3+32)/3 = (n+32)/3+1 := by omega
    rw [shift, Nat.pow_succ]
    exact Nat.le_trans grow (Nat.mul_le_mul_right 2 (order_from_31 n))

theorem large_order_bound (p : Nat) (hp : 31 ≤ p) : p*(p-1) ≤ 2^((p+1)/3) := by
  have h := order_from_31 (p-31)
  simpa only [show p-31+31 = p by omega, show p-31+30 = p-1 by omega,
    show p-31+32 = p+1 by omega] using h

end LiebPaper3.Affine
