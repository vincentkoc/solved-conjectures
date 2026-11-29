import Green51ThinnedAddressFibres

/-! # Counting pure data shifts after deleting selected points -/

open scoped Pointwise

open Finset Green50Downsets Green51AddressPopularity Green53ParityThreshold
open scoped Classical
namespace Green51ThinnedAddresses

def starts {m : ℕ} (B : Finset (Cube m)) (v : Cube m) := B.filter fun x => v+x∈B

theorem altered_zero {m : ℕ} {i j : Fin m} {k : ℕ} {x : Cube m} (h : x∈altered i j k) : x i=0 := by
  rcases mem_union.mp h with h|h
  · exact (mem_filter.mp (mem_filter.mp h).1).2
  · exact (mem_filter.mp (mem_filter.mp (selected_sub i j k h)).1).2

theorem no_starts {m : ℕ} (i j : Fin m) (k : ℕ) (v : Cube m) (h : v i≠0) :
    starts (altered i j k) v=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hx,hy⟩ := mem_filter.mp hx
  have a := altered_zero hx
  have b := altered_zero hy
  simp only [Pi.add_apply,a,add_zero] at b
  exact h b

theorem spare_bound {m : ℕ} (i j : Fin m) (k : ℕ) (v : Cube m) (h : v j≠0) :
    (starts (altered i j k) v).card≤2*k := by
  let S := selected i j k
  have sub : starts (altered i j k) v ⊆ S ∪ S.map (Equiv.addLeft v).toEmbedding := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    rcases mem_union.mp hx with base|sel
    · apply mem_union_right
      have xj := (mem_filter.mp base).2
      rcases mem_union.mp hy with base'|sel'
      · have := (mem_filter.mp base').2
        exact (h (by simpa [Pi.add_apply,xj] using this)).elim
      · exact mem_map.mpr ⟨v+x,sel',by ext u; simp [Pi.add_apply,←add_assoc,show ∀ a:F, a+a=0 from by decide]⟩
    · exact mem_union_left _ sel
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ S.card+(S.map (Equiv.addLeft v).toEmbedding).card := card_union_le ..
    _ ≤ 2*k := by rw [card_map]; change (selected i j k).card+_≤_; rw [selected_card]; omega

end Green51ThinnedAddresses

#print axioms Green51ThinnedAddresses.starts
#print axioms Green51ThinnedAddresses.altered_zero
#print axioms Green51ThinnedAddresses.no_starts
#print axioms Green51ThinnedAddresses.spare_bound
