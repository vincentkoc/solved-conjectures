import Green51NineteenCompletions
import Green51EightPointSubsets

/-! # Octad counts after deleting a site from a twenty-point extremizer -/

open Finset Green50Downsets Green50Sharp Green51SimplexSection Green51TwentyLabelCount
open Green51TwentyCodeModels Green51TenDimensions Green51SystematicChecks
open scoped Classical Pointwise
namespace Green51NineteenCompletions
local notation "V" => Cube 12

def remaining (k : Fin 21) (j : Fin 20) :=
  (univ.filter (fun u : Fin 128 => bitCount (row k u) 20=8 ∧ (row k u).testBit j.val=false)).card

theorem erased (k : Fin 21) (j : Fin 20) :
    (octads ((labelSet k).erase (site k j))).card=remaining k j := by
  have im := image_erase (injective_site k) univ j
  change (univ.erase j).image (site k)=(labelSet k).erase (site k j) at im
  rw [←im,count _ (injective_site k) (code k)]
  unfold remaining
  congr 1
  apply filter_congr
  intro u _
  rw [code_apply,point_weight,subset_erase]
  cases h : (row k u).testBit j.val <;> simp [supp,point,h]

theorem possible (A : Finset V) (size : A.card=19) (ext : ∃ x∉A,Extremal (insert x A)) :
    (octads A).card ∈ ({27,28,29,31,32,33,35,37,45} : Finset ℕ) := by
  obtain ⟨k,hk,d,hd,equiv⟩ := (extends_iff A size).mp ext
  obtain ⟨j,_,rfl⟩ := mem_image.mp hd
  rw [octads_eq equiv,erased]
  exact (show ∀ k∈surviving,∀ j : Fin 20,
    remaining k j∈({27,28,29,31,32,33,35,37,45}:Finset ℕ) by decide +kernel) k hk j

end Green51NineteenCompletions
#print axioms Green51NineteenCompletions.possible