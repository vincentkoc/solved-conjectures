import Green51SixteenExtensionCertificates

/-! # Deletion degrees of the sixteen- and seventeen-point representatives -/

open Finset Green50Downsets Green51GolayWitnesses Green51SixteenCases Green51FourSpace Green51SixteenSites
namespace Green51OrbitPopulations

def labels : Fin 4 → List ℕ
  | 0 => units ++ firstExtra
  | 1 => units ++ secondExtra
  | 2 => units ++ Green51SixteenMaximal.extra
  | 3 => units.tail ++ [1393,1468,734,367,183,1938]

def deletionDegrees : Fin 4 → List ℕ
  | 0 => [1024,184,184,184,184,184,184,184,184,184,184,184,184,184,184,184]
  | 1 => [81,81,184,184,81,81,184,184,81,81,184,184,184,81,81,184]
  | 2 => [72,72,72,72,72,72,184,184,72,72,72,184,72,72,72,184]
  | 3 => [32,28,32,32,32,32,28,32,32,32,32,32,32,32,32,32,32]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem exact_deletions (i : Fin 4) :
    (labels i).map (fun x => (available ((labels i).filter (fun u => u != x))).card)=deletionDegrees i := by
  fin_cases i <;> decide +kernel

end Green51OrbitPopulations
#print axioms Green51OrbitPopulations.exact_deletions
