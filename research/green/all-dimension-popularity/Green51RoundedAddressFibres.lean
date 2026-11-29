import Green51BalancedAddresses

/-! # Balanced binary addresses for every number of data bits -/

open scoped Pointwise

open Finset Green50Downsets Green51AddressPopularity Green53ParityThreshold
open scoped Classical
namespace Green51UnevenAddresses

def slots (Q m : ℕ) : ℕ := (Q-1)/m+1

noncomputable def selector (s m : ℕ) (hm : 0 < m) (u : Cube s) : Fin m :=
  ⟨(address s u).val%m,Nat.mod_lt _ hm⟩

noncomputable def decode (s m : ℕ) (hm : 0 < m) (u : Cube s) : Fin m × Fin (slots (2^s) m) :=
  ⟨selector s m hm u, (address s u).val/m, by
    have low := (address s u).isLt
    have h := Nat.div_le_div_right (c:=m) (show (address s u).val≤2^s-1 by omega)
    change _ < (2^s-1)/m+1
    omega⟩

theorem decode_injective (s m : ℕ) (hm : 0 < m) : Function.Injective (decode s m hm) := by
  intro u v eq
  have rem : (address s u).val%m=(address s v).val%m := congrArg (fun p => p.1.val) eq
  have quot : (address s u).val/m=(address s v).val/m := congrArg (fun p => p.2.val) eq
  apply (address s).injective
  apply Fin.ext
  have a := Nat.mod_add_div (address s u).val m
  have b := Nat.mod_add_div (address s v).val m
  rw [rem,quot] at a
  omega

theorem balanced (s m : ℕ) (hm : 0 < m) (S : Finset (Fin m)) :
    (univ.filter fun u : Cube s => selector s m hm u∈S).card ≤ S.card*slots (2^s) m := by
  let I := univ.filter fun u : Cube s => selector s m hm u∈S
  let J := S ×ˢ (univ : Finset (Fin (slots (2^s) m)))
  have sub : I.image (decode s m hm) ⊆ J := by
    intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨(mem_filter.mp hu).2,mem_univ _⟩
  have a := card_le_card sub
  rw [card_image_of_injective _ (decode_injective s m hm)] at a
  simpa [J] using a

end Green51UnevenAddresses

#print axioms Green51UnevenAddresses.slots
#print axioms Green51UnevenAddresses.selector
#print axioms Green51UnevenAddresses.decode
#print axioms Green51UnevenAddresses.decode_injective
#print axioms Green51UnevenAddresses.balanced
