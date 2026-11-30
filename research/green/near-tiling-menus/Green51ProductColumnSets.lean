import Green51TranslatePartitionBound
import Green51TilingTransversals

/-! # Representation counts as column sizes for product subgroups -/

open scoped Pointwise

open Finset Green51ExactTilingMenus
namespace Green51NearTilingMenus
open scoped Classical Pointwise
variable (H K : Type*) [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K]

def column (B : Finset (H × K)) (k : K) := univ.filter fun h => (h,k)∈B

def assemble (c : K → Finset H) : Finset (H × K) := univ.filter fun x => x.1∈c x.2

def split_columns : Finset (H × K) ≃ (K → Finset H) where
  toFun := column H K
  invFun := assemble H K
  left_inv B := by ext ⟨h,k⟩;simp [assemble,column]
  right_inv c := by funext k;ext h;simp [assemble,column]

theorem row_filter (B : Finset (H × K)) (k : K) :
    B.filter (fun x => x.2=k)=(column H K B k).image (fun h => (h,k)) := by
  ext ⟨h,j⟩
  simp [column,Prod.mk.injEq]
  aesop

theorem cardinal_sum (B : Finset (H × K)) : ∑ k:K,(column H K B k).card=B.card := by
  have h := sum_card_fiberwise_eq_card_filter B (univ : Finset K) Prod.snd
  have card (k : K) : (B.filter (fun x => x.2=k)).card=(column H K B k).card := by
    rw [row_filter,card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)]
  simpa [card] using h

variable [AddGroup H] [AddGroup K]

theorem column_representation (B : Finset (H × K)) (h : H) (k : K) :
    representation B (product_tile H K) (h,k)=(column H K B k).card := by
  have cond (v : H × K) : v∈preimages (product_tile H K) (h,k) ↔ v.2=k := by
    constructor
    · intro mem
      obtain ⟨⟨a,j⟩,ha,eq⟩ := mem_image.mp mem
      have hj : j=0 := mem_singleton.mp (mem_product.mp ha).2
      subst j
      simpa using (congrArg Prod.snd eq).symm
    · rcases v with ⟨u,j⟩
      intro eq
      change j=k at eq
      subst j
      exact mem_image.mpr ⟨(-u+h,0),mem_product.mpr ⟨mem_univ _,mem_singleton_self _⟩,by ext <;> simp [sub_eq_add_neg]⟩
  have eq : B∩preimages (product_tile H K) (h,k)=B.filter (fun x => x.2=k) := by ext v;simp only [mem_filter,mem_inter,cond]
  rw [representation,eq,row_filter,card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)]

end Green51NearTilingMenus

#print axioms Green51NearTilingMenus.column
#print axioms Green51NearTilingMenus.assemble
#print axioms Green51NearTilingMenus.split_columns
#print axioms Green51NearTilingMenus.cardinal_sum
#print axioms Green51NearTilingMenus.row_filter
#print axioms Green51NearTilingMenus.column_representation
