module
public import LiebPaper3.Spec.Matching

@[expose] public section
namespace LiebPaper3.Matching

theorem five_inventory : inventory 5 = true := by decide +kernel
theorem seven_inventory : inventory 7 = true := by decide +kernel
theorem principal_incidences : [5,7].all (fun p => [4,5].all (incidence p)) = true := by decide +kernel
theorem averaging_constants : averaging := by unfold averaging; decide +kernel

theorem coefficient (t : Q) : q 2 35 + q 4 5 * weight7 t = (t+4)/27 := by
  have h₂ : 35 * q 2 35 = 2 := by decide +kernel
  have h₄ : 5 * q 4 5 = 4 := by decide +kernel
  have h₁ : 14 * q 1 14 = 1 := by decide +kernel
  unfold weight7
  grind

theorem tangent (x : Q) : x^3 - 12*x + 16 = (x-2)^2*(x+4) := by grind

end LiebPaper3.Matching
