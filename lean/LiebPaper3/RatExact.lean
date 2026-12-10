module
public import Init.Data.Rat.Lemmas

@[expose] public section
namespace LiebPaper3

/-- Lean's reduced integer numerator and positive natural denominator. -/
abbrev Q := Rat
abbrev q (n : Int) (d : Nat) : Q := mkRat n d

namespace Q
abbrev add (a b : Q) := a + b
abbrev sub (a b : Q) := a - b
abbrev mul (a b : Q) := a * b
abbrev div (a b : Q) := a / b
abbrev pow (a : Q) (n : Nat) := a ^ n
abbrev le (a b : Q) := a ≤ b
abbrev lt (a b : Q) := a < b
abbrev eq (a b : Q) := a = b

theorem denominator_positive (a : Q) : 0 < a.den := a.den_pos
theorem le_cross (a b : Q) : le a b ↔ a.num * b.den ≤ b.num * a.den := Rat.le_iff a b
theorem lt_cross (a b : Q) : lt a b ↔ a.num * b.den < b.num * a.den := Rat.lt_iff a b
theorem eq_cross (a b : Q) : eq a b ↔ a.num * b.den = b.num * a.den := Rat.eq_iff_mul_eq_mul

/-- Cross multiplication also works on the original, possibly unreduced operands. -/
theorem fraction_le (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    q a b ≤ q c d ↔ a * d ≤ c * b := by
  have bpos : (0 : Int) < b := by exact_mod_cast hb
  have dpos : (0 : Int) < d := by exact_mod_cast hd
  change Rat.divInt a (b : Int) ≤ Rat.divInt c (d : Int) ↔ _
  rw [Rat.le_iff_sub_nonneg, Rat.divInt_sub_divInt _ _ (Int.ne_of_gt dpos) (Int.ne_of_gt bpos),
      Rat.divInt_nonneg_iff_of_pos_right (Int.mul_pos dpos bpos), Int.sub_nonneg]

theorem add_associative (a b c : Q) : add (add a b) c = add a (add b c) := Rat.add_assoc ..
theorem mul_distributes (a b c : Q) : mul a (add b c) = add (mul a b) (mul a c) := Rat.mul_add ..
theorem div_cancels (a b : Q) (h : b ≠ 0) : div (mul a b) b = a := Rat.mul_div_cancel h
end Q

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

/-- Falling factorial divided by k!. Recursion is in k, including when n is huge. -/
def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => falling n k * (n-k)

def choose (n k : Nat) := falling n k / factorial k

theorem factorial_succ (n : Nat) : factorial (n+1) = (n+1) * factorial n := rfl
theorem choose_zero (n : Nat) : choose n 0 = 1 := by simp [choose, falling, factorial]

end LiebPaper3
