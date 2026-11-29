import Green51ForbiddenDirectionSlices

/-! # Double counting the extensions of sets that avoid specified sums -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise
namespace Green51PartitionFailure
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]

theorem avoiding_growth (A T : Finset V) (nz : 0∉T) (j : ℕ) :
    (avoiding A T j).card*(A.card-(T.card+1)*j) ≤ (avoiding A T (j+1)).card*(j+1) := by
  classical
  apply card_mul_le_card_mul (fun (C D : Finset V) => C⊆D)
  · intro C hc
    have size := (mem_powersetCard.mp (mem_filter.mp hc).1).2
    have ex : (safe_points A C T).image (fun x => insert x C) ⊆
        (avoiding A T (j+1)).bipartiteAbove (fun (C D : Finset V) => C⊆D) C := by
      rintro _ hh
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
      exact mem_filter.mpr ⟨insert_avoids nz hc hx,subset_insert _ _⟩
    have inj : Set.InjOn (fun x => insert x C) (safe_points A C T) := by
      intro x hx y _ eq'
      change insert x C=insert y C at eq'
      have xin : x∈insert y C := by rw [←eq'];exact mem_insert_self _ _
      exact (mem_insert.mp xin).resolve_right (fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h))
    have lower := (safe_card A C T).trans ((card_image_of_injOn inj).ge.trans (card_le_card ex))
    simpa only [size] using lower
  · intro D hD
    have sz := (mem_powersetCard.mp (mem_filter.mp hD).1).2
    have inc : (avoiding A T j).bipartiteBelow (fun (C D : Finset V) => C⊆D) D ⊆ D.powersetCard j := by
      intro C hc
      obtain ⟨good,sub⟩ := mem_filter.mp hc
      exact mem_powersetCard.mpr ⟨sub,(mem_powersetCard.mp (mem_filter.mp good).1).2⟩
    exact (card_le_card inc).trans_eq (by simp [sz,Nat.choose_succ_self_right])

end Green51PartitionFailure

#print axioms Green51PartitionFailure.avoiding_growth
