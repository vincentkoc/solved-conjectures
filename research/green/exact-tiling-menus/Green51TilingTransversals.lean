import Green51FiniteTilingMenus
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Card

/-! # Product transversals attain the packing bound -/

open scoped Pointwise

open Finset Function
namespace Green51ExactTilingMenus
open scoped Classical Pointwise
variable (H K : Type*) [AddGroup H] [AddGroup K] [DecidableEq H] [DecidableEq K] [Fintype H] [Fintype K]

noncomputable def product_tile : Finset (H × K) := univ ×ˢ {0}

noncomputable def transversal (f : K → H) : Finset (H × K) :=
  univ.image (fun k => (f k,k))

theorem transversal_injective : Injective (transversal H K) := by
  intro f g eq
  funext k
  have mem : (f k,k)∈transversal H K f := mem_image.mpr ⟨k,mem_univ _,rfl⟩
  rw [eq] at mem
  obtain ⟨j,_,same⟩ := mem_image.mp mem
  obtain rfl : j=k := congrArg Prod.snd same
  exact (congrArg Prod.fst same).symm

theorem product_transversal_cover (f : K → H) :
    transversal H K f+product_tile H K=univ := by
  apply eq_univ_of_forall
  rintro ⟨h,k⟩
  refine mem_add.mpr ⟨(f k,k),mem_image.mpr ⟨k,mem_univ _,rfl⟩,
    (-f k+h,0),mem_product.mpr ⟨mem_univ _,mem_singleton_self _⟩,?_⟩
  ext <;> simp

theorem sharp_product_count : (covers {product_tile H K} (Fintype.card K)).card=(Fintype.card H)^(Fintype.card K) := by
  classical
  have cardf (f : K → H) : (transversal H K f).card=Fintype.card K := by
    simpa [transversal] using (card_image_of_injective (univ : Finset K)
      (show Injective (fun k : K => (f k,k)) from fun _ _ eq => congrArg Prod.snd eq))
  have inc : univ.image (transversal H K)⊆covers {product_tile H K} (Fintype.card K) := by
    rintro B mem
    obtain ⟨f,_,rfl⟩ := mem_image.mp mem
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,cardf f⟩,
      product_tile H K,mem_singleton_self _,product_transversal_cover H K f⟩
  apply le_antisymm
  · have h := cover_count {product_tile H K} (b:=Fintype.card K) (Fintype.card_pos (α:=H))
        (by simp [Nat.mul_comm] : Fintype.card (H × K)=Fintype.card K*Fintype.card H)
        (by simp [product_tile])
    simpa using h
  · simpa only [card_image_of_injective _ (transversal_injective H K),card_univ,Fintype.card_fun] using card_le_card inc

end Green51ExactTilingMenus

#print axioms Green51ExactTilingMenus.product_tile
#print axioms Green51ExactTilingMenus.transversal
#print axioms Green51ExactTilingMenus.transversal_injective
#print axioms Green51ExactTilingMenus.product_transversal_cover
#print axioms Green51ExactTilingMenus.sharp_product_count
