import Erdos478GapDiscriminantInputs

/-! The fourteen integral gap discriminants reduced modulo 19. -/

namespace Erdos478.DiscriminantCharacters
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem checked_mod_19 (j : Fin 14) : gapValue 19 (lengthAt j) = some (residues 6 j) := by
  fin_cases j <;> decide +kernel

#print axioms checked_mod_19
end Erdos478.DiscriminantCharacters
