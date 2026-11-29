import Green51RoundedAddressInputs

/-! # Complementary half-slices under a spare binary coordinate -/

open scoped Pointwise

open Finset Green50Downsets Green51AddressPopularity Green53ParityThreshold
open scoped Classical
namespace Green51ThinnedAddresses

def pool {m : ℕ} (i j : Fin m) (b : F) : Finset (Cube m) :=
  (univ.filter fun x : Cube m => x i=0).filter fun x => x j=b

theorem quarter {m : ℕ} {i j : Fin m} (ne : i≠j) (b : F) : 4*(pool i j b).card=2^m := by
  let R := univ.filter fun x : Cube m => x i=0
  have half : 2*R.card=2^m := by simpa only [R,card_filter] using half_coordinate i
  let u : Cube m := Pi.single j 1
  have ui : u i=0 := Pi.single_eq_of_ne ne _
  have uj : u j=1 := Pi.single_eq_same ..
  have swap (x : Cube m) : x+u∈pool i j 1 ↔ x∈pool i j 0 := by
    simp [pool,Pi.add_apply,ui,uj]
  let B := pool i j 0
  let T := pool i j 1
  have eq : B.map (Equiv.addRight u).toEmbedding=T := by
    ext x
    obtain ⟨y,rfl⟩ := (Equiv.addRight u).surjective x
    simpa [B,T] using (swap y).symm
  have same : B.card=T.card := by rw [←eq,card_map]
  have all := card_filter_add_card_filter_not (s:=R) (fun x : Cube m => x j=0)
  have binary : ∀ x:F, x=0 ∨ x=1 := by decide
  have other : R.filter (fun x => x j≠0)=T := by
    ext x
    rcases binary (x j) with h|h <;> simp [T,pool,R,h]
  change B.card+_=R.card at all
  rw [other] at all
  rcases binary b with rfl|rfl
  · change 4*B.card=2^m
    omega
  · change 4*T.card=2^m
    omega

noncomputable def selected {m : ℕ} (i j : Fin m) (k : ℕ) : Finset (Cube m) :=
  Classical.choose (exists_subset_card_eq (s:=pool i j 1) (min_le_right k _))

theorem selected_card {m : ℕ} (i j : Fin m) (k : ℕ) :
    (selected i j k).card=min k (pool i j 1).card :=
  (Classical.choose_spec (exists_subset_card_eq (s:=pool i j 1) (min_le_right k _))).2

theorem selected_sub {m : ℕ} (i j : Fin m) (k : ℕ) : selected i j k⊆pool i j 1 :=
  (Classical.choose_spec (exists_subset_card_eq (s:=pool i j 1) (min_le_right k _))).1

noncomputable def altered {m : ℕ} (i j : Fin m) (k : ℕ) := pool i j 0 ∪ selected i j k

theorem altered_card {m : ℕ} (i j : Fin m) (k : ℕ) :
    (altered i j k).card=(pool i j 0).card+min k (pool i j 1).card := by
  have dis : Disjoint (pool i j 0) (selected i j k) := by
    apply disjoint_left.mpr
    intro x hx hs
    have zero := (mem_filter.mp hx).2
    have one := (mem_filter.mp (selected_sub i j k hs)).2
    exact zero_ne_one (zero.symm.trans one)
  rw [altered,card_union_of_disjoint dis,selected_card]

end Green51ThinnedAddresses

#print axioms Green51ThinnedAddresses.pool
#print axioms Green51ThinnedAddresses.quarter
#print axioms Green51ThinnedAddresses.selected
#print axioms Green51ThinnedAddresses.selected_card
#print axioms Green51ThinnedAddresses.selected_sub
#print axioms Green51ThinnedAddresses.altered
#print axioms Green51ThinnedAddresses.altered_card
