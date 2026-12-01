import Erdos722ErasedDirectionPlaneImage
import Mathlib.Data.Set.Card

/-! The full target plane is covered: an injective image of the
scalar square lies in a flat parametrized by an equally large square. -/
namespace Erdos722.ErasedDirections
open Set SublinePencils
variable {K L : Type*} [Field K] [Field L] [Finite L]

theorem flat_card_le (F : Subfield L) (x u v : L) : (flat F x u v).ncard≤Nat.card F*Nat.card F := by
  let h (z : F×F) := x+(z.1:L)*u+(z.2:L)*v
  have eq : flat F x u v=range h := by
    ext z
    exact ⟨fun ⟨a,b,e⟩ ↦ ⟨⟨a,b⟩,e.symm⟩,fun ⟨⟨a,b⟩,e⟩ ↦ ⟨a,b,e.symm⟩⟩
  rw [eq,←Nat.card_prod]
  exact Nat.card_le_card_of_surjective _ (@rangeFactorization_surjective _ _ h)

theorem plane_image_full (E : Subfield K) (F : Subfield L) (f : K ↪ L) (x d w : K)
    (d0 : d≠0) (out : w∉axis E 0 d) (equal : Nat.card E=Nat.card F)
    (test : mapsOtherDirections E F f d) (c : E) (c0 : c≠0) (c1 : c≠1) :
    range (fun z : E×E ↦ f (coord E x d w z.1 z.2))=chartFlat E F f x d w := by
  refine eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    exact plane_image_subset E F f x d w out test c c0 c1 i j
  · rw [ncard_range_of_injective (f:=fun z : E×E ↦ f (coord E x d w z.1 z.2)) (f.injective.comp (coord_injective E x d w d0 out)),Nat.card_prod,equal]
    exact flat_card_le _ _ _ _

#print axioms flat_card_le
#print axioms plane_image_full
end Erdos722.ErasedDirections
