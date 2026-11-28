import Green51OctadLists
import Green51TwentyCodeCases

/-! # Distinguishing the twenty-one affine orbits by pair incidences -/

open Finset Green50Downsets Green51SimplexSection Green51AffineCodeOrbits
namespace Green51TwentyCodeModels

set_option Elab.async false

def pairTotals : Fin 21 → ℕ := ![38144, 23016, 21056, 21248, 32368, 25072, 27896, 21392, 18656, 18600, 23896, 20216, 19448, 35144, 33840, 24960, 30152, 21320, 29768, 28776, 34672]

/-- Materialize each short list once. Both the list equality and its numerical
incidence sum are certified by kernel reduction. -/
elab "certify_octads " k:num : tactic => do
  let j := k.getNat
  if h : j < 21 then
    let values := (octads ⟨j,h⟩).toArray.map (fun n => Lean.Syntax.mkNumLit (toString n))
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      rw [show octads $k = [$[$values],*] by decide +kernel]))
  else
    throwError "code index out of range"

local macro "energy_case " name:ident k:num : command =>
  `(private theorem $name : listEnergy (octads $k) = pairTotals $k := by
      certify_octads $k
      decide +kernel)

energy_case total0 0
energy_case total1 1
energy_case total2 2
energy_case total3 3
energy_case total4 4
energy_case total5 5
energy_case total6 6
energy_case total7 7
energy_case total8 8
energy_case total9 9
energy_case total10 10
energy_case total11 11
energy_case total12 12
energy_case total13 13
energy_case total14 14
energy_case total15 15
energy_case total16 16
energy_case total17 17
energy_case total18 18
energy_case total19 19
energy_case total20 20

private theorem totals (k : Fin 21) : listEnergy (octads k) = pairTotals k := by
  fin_cases k
  · exact total0
  · exact total1
  · exact total2
  · exact total3
  · exact total4
  · exact total5
  · exact total6
  · exact total7
  · exact total8
  · exact total9
  · exact total10
  · exact total11
  · exact total12
  · exact total13
  · exact total14
  · exact total15
  · exact total16
  · exact total17
  · exact total18
  · exact total19
  · exact total20

theorem energy_model (k : Fin 21) : energy (augmented (site k)).ker = pairTotals k :=
  (listEnergy_eq k).trans (totals k)

theorem code_index {j k : Fin 21} (h : Equivalent (augmented (site j)).ker
    (augmented (site k)).ker) : j=k := by
  have eq := energy_eq h
  rw [energy_model,energy_model] at eq
  exact (show Function.Injective pairTotals by decide +kernel) eq

theorem orbit_index {j k : Fin 21} (h : ∃ (g : Cube 12 ≃ₗ[ZMod 2] Cube 12) (t : Cube 12),
    (labelSet j).image (fun x => g x+t) = labelSet k) : j=k :=
  code_index ((orbit_iff (0 : Fin 20) (site j) (site k) (injective_site j)).mp h)

end Green51TwentyCodeModels
#print axioms Green51TwentyCodeModels.energy_model
#print axioms Green51TwentyCodeModels.code_index
#print axioms Green51TwentyCodeModels.orbit_index
