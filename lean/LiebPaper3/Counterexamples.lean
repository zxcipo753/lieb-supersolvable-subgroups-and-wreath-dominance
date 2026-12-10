module
public import LiebPaper3.Spec.Obstructions

@[expose] public section
namespace LiebPaper3.Obstructions

theorem fock_data : quadraticData := by unfold quadraticData; decide +kernel
/-- Expand the six terms of the Gram permanent with its three distinct entries. -/
theorem gram_polynomial (z : Q) : gramPermanent baseForms z = 6+10*z+6*z^2+18*z^3 := by
  let a := 1+z*3
  let b := 1+z*1
  let c := 1+z*(-1)
  change a*(a*(b*1)) + (b*(b*(b*1)) + (b*(c*(c*1)) +
    (a*(c*(c*1)) + (c*(b*(c*1)) + (c*(a*(c*1)) + 0))))) = _
  dsimp only [a,b,c]
  grind

theorem super_wick_gap : quadraticGap := by unfold quadraticGap; decide +kernel
theorem higher_degree_witnesses : (List.range' 2 7).all higher = true := by decide +kernel
theorem tetrahedral_gap : tetrahedral := by unfold tetrahedral; decide +kernel

end LiebPaper3.Obstructions
