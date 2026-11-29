import Green51ThinnedAddressPairs

/-! # A high-weight direction reaches one address and at most twice its retained spare slice -/

open scoped Pointwise

open Finset Green50Downsets Green51AddressPopularity Green51TopLayers Green53ParityThreshold
open scoped Classical
namespace Green51ThinnedAddresses

noncomputable def bit {s : ℕ} (y : Cube s) : Fin (2^s+1) := (address s y).castSucc

noncomputable def slice {s : ℕ} (k : ℕ) (y : Cube s) := altered (bit y) (Fin.last (2^s)) k

noncomputable def product (s k : ℕ) : Finset (Cube (2^s+1) × Cube s) :=
  univ.filter fun p => p.1∈slice k p.2

theorem slice_card {s : ℕ} (k : ℕ) (y : Cube s) (cap : 4*k≤2^(2^s+1)) :
    4*(slice k y).card=2^(2^s+1)+4*k := by
  have ne : bit y≠Fin.last (2^s) := Fin.castSucc_ne_last _
  have h0 := quarter ne 0
  have h1 := quarter ne 1
  rw [slice,altered_card,min_eq_left (by omega)]
  omega

theorem product_card (s k : ℕ) (cap : 4*k≤2^(2^s+1)) :
    4*(product s k).card=2^s*(2^(2^s+1)+4*k) := by
  have cnt : (product s k).card=∑ y : Cube s, (slice k y).card := by
    simp only [product,card_filter,Fintype.sum_prod_type]
    rw [sum_comm]
    simp
  rw [cnt,mul_sum]
  simp_rw [slice_card k _ cap]
  simp [Green50Downsets.Cube]

theorem product_starts (s k : ℕ) (v : Cube (2^s+1)) :
    ((product s k).filter fun p => (v,0)+p∈product s k).card=∑ y : Cube s, (starts (slice k y) v).card := by
  simp only [product,filter_filter,mem_filter,mem_univ,true_and,Prod.fst_add,Prod.snd_add,
    zero_add,card_filter,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have eq : (univ.filter (fun x : Cube (2^s+1) => x∈slice k y ∧ v+x∈slice k y))=starts (slice k y) v := by
    ext x
    simp [starts]
  simpa only [card_filter] using congrArg Finset.card eq

theorem direction_bound (s k : ℕ) (v : Cube (2^s+1)) (small : (zeros v).card≤1) :
    ((product s k).filter fun p => (v,0)+p∈product s k).card≤2*k := by
  rw [product_starts]
  have unique := card_le_one.mp small
  have memz (i : Fin (2^s+1)) (h : v i=0) : i∈zeros v := by simpa [zeros] using h
  by_cases ex : ∃ y : Cube s, v (bit y)=0
  · obtain ⟨y,hy⟩ := ex
    have last : v (Fin.last (2^s))≠0 := fun h => Fin.castSucc_ne_last _ (unique _ (memz _ hy) _ (memz _ h))
    rw [sum_eq_single y]
    · exact spare_bound _ _ _ _ last
    · intro z _ ne
      have nz : v (bit z)≠0 := by
        intro hz
        exact ne ((address s).injective (Fin.castSucc_injective _ (unique _ (memz _ hz) _ (memz _ hy))))
      rw [slice,no_starts _ _ _ _ nz,card_empty]
    · simp
  · have all (y : Cube s) : v (bit y)≠0 := fun h => ex ⟨y,h⟩
    simp_rw [slice,no_starts _ _ _ _ (all _),card_empty]
    simp

end Green51ThinnedAddresses

#print axioms Green51ThinnedAddresses.bit
#print axioms Green51ThinnedAddresses.slice
#print axioms Green51ThinnedAddresses.product
#print axioms Green51ThinnedAddresses.slice_card
#print axioms Green51ThinnedAddresses.product_card
#print axioms Green51ThinnedAddresses.product_starts
#print axioms Green51ThinnedAddresses.direction_bound
