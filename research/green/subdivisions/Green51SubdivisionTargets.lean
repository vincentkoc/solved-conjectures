import Green51SubdivisionCutMaps
import Green51ProjectiveShortening

/-! # The projective cube targets of every odd Fano subdivision -/

namespace Green51OddSubdivision
open Finset Green53ParityThreshold Green51FanoLinePacking Green51ProjectiveWords

theorem projective_limit (s k:ℕ) (maps:MapsTo (edge s) k) :
    3*(2*k+1) ≤ 7*(2*s+1) := by
  obtain ⟨w,hw⟩ := (maps_iff (edge s) k).1 maps
  have b := target_bound s w (fun x q => by rw [Green51OddWordPaths.one_errors];exact (hw x q).le)
  simpa [Fintype.card_option] using b

theorem projective_maximum {s k:ℕ} (size:width s=2*k+1) :
    MapsTo (edge s) k ∧ ∀ l, MapsTo (edge s) l → l≤k := by
  obtain ⟨L,good⟩ := realize (size ▸ width_feasible s)
  let e : Option (Fin (2*k)) ≃ Fin (2*k+1) := Fintype.equivOfCardEq (by simp [Fintype.card_option])
  constructor
  · apply (maps_iff (edge s) k).2
    refine ⟨fun x i => L x (e i),fun x q => ?_⟩
    have one := good x q
    rw [Green51OddWordPaths.one_errors,card_filter] at one
    rw [card_filter]
    exact (e.sum_comp (fun i => if L (x+edge s q) i=L x i then (1:ℕ) else 0)).trans one
  · intro l h
    have e := (width_optimal s).2.2 _ (show Odd (2*l+1) from ⟨l,rfl⟩) (projective_limit s l h)
    omega
end Green51OddSubdivision

namespace Green51OddSubdivision
open Green51FanoLinePacking Green51ProjectiveWords

/-- All projective cube targets, in their usual unit-vector and all-ones presentation. -/
theorem projective_iff (s k:ℕ) :
    MapsTo (edge s) k ↔ 3*(2*k+1) ≤ 7*(2*s+1) := by
  refine ⟨projective_limit s k,fun cap => ?_⟩
  obtain ⟨l,eq⟩ := (width_optimal s).1
  have le := (width_optimal s).2.2 _ (show Odd (2*k+1) from ⟨k,rfl⟩) cap
  exact downward (edge s) (show k≤l by omega) (projective_maximum eq).1

end Green51OddSubdivision

#print axioms Green51OddSubdivision.projective_limit
#print axioms Green51OddSubdivision.projective_maximum
#print axioms Green51OddSubdivision.projective_iff
