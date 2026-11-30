import Green51FullMatchingStars

/-! # Six matching choices for three marked star centres -/

open scoped Pointwise

open Finset Green51SixBlocks Green51MatchingFrequency
open scoped BigOperators
namespace Green51SharedMarkStability

def centres : Fin 20 → Finset Site := ![{0,1,2}, {0,1,3}, {0,1,4}, {0,1,5}, {0,2,3}, {0,2,4}, {0,2,5}, {0,3,4}, {0,3,5}, {0,4,5}, {1,2,3}, {1,2,4}, {1,2,5}, {1,3,4}, {1,3,5}, {1,4,5}, {2,3,4}, {2,3,5}, {2,4,5}, {3,4,5}]
private def innerTable : Fin 20 → Fin 3 → Fin 15 := ![![12,9,5],
  ![12,6,10],
  ![9,6,2],
  ![5,10,2],
  ![12,3,1],
  ![9,3,7],
  ![5,1,7],
  ![6,3,14],
  ![10,1,14],
  ![2,7,14],
  ![12,0,8],
  ![9,0,13],
  ![5,8,13],
  ![6,0,4],
  ![10,8,4],
  ![2,13,4],
  ![3,0,11],
  ![1,8,11],
  ![7,13,11],
  ![14,4,11]]
private def crossTable : Fin 20 → Fin 3 → Fin 15 := ![![13,1,6],
  ![4,1,9],
  ![4,7,12],
  ![4,7,12],
  ![11,10,9],
  ![11,2,12],
  ![11,2,12],
  ![11,2,12],
  ![11,2,12],
  ![11,10,9],
  ![11,10,9],
  ![11,2,12],
  ![11,2,12],
  ![11,2,12],
  ![11,2,12],
  ![11,10,9],
  ![4,7,12],
  ![4,7,12],
  ![4,1,9],
  ![13,1,6]]
private def asEdge (e : Fin 15) : Edge := (⟨e.val/3,by omega⟩,⟨e.val%3,by omega⟩)
def innerEdge (u : Fin 20) (i : Fin 3) := asEdge (innerTable u i)
def trial (u : Fin 20) (k : Fin 6) : Finset Edge :=
  let i : Fin 3 := ⟨k.val/2,by omega⟩
  if k.val%2=0 then {innerEdge u i} else {innerEdge u i,asEdge (crossTable u i)}
def sees (H M : Finset Edge) : Bool := decide ((M∩H).card%2=1)
def visits (u : Fin 20) (v : Site) : ℕ :=
  (univ.filter (fun k : Fin 6 => sees (starAt v) (trial u k)=true)).card

theorem cover_three : ∀ a b c : Site, ∃ u : Fin 20, a∈centres u ∧ b∈centres u ∧ c∈centres u := by
  decide +kernel

theorem trial_matching : ∀ u k, IsMatching (trial u k) := by unfold IsMatching;decide +kernel
theorem trial_mass : ∀ u : Fin 20, (∑ k : Fin 6,(trial u k).card)=9 := by decide +kernel
theorem trial_visits : ∀ u v, visits u v=if v∈centres u then 1 else 5 := by decide +kernel
theorem first_singleton (u : Fin 20) : trial u 0={innerEdge u 0} := rfl
theorem centre_clear : ∀ u : Fin 20, ∀ v∈centres u, innerEdge u 0∉starAt v := by decide +kernel
theorem visits_once (u : Fin 20) (v : Site) (hv : v∈centres u) : visits u v=1 := by
  simpa [hv] using trial_visits u v

end Green51SharedMarkStability

#print axioms Green51SharedMarkStability.cover_three
#print axioms Green51SharedMarkStability.trial_matching
#print axioms Green51SharedMarkStability.trial_mass
#print axioms Green51SharedMarkStability.trial_visits
#print axioms Green51SharedMarkStability.first_singleton
#print axioms Green51SharedMarkStability.centre_clear
#print axioms Green51SharedMarkStability.visits_once
