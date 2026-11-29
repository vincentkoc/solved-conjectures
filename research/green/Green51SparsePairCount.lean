import Green51SparseBounds

/-! # Counting sums when the double excludes a linear three-space -/

open Finset Module
open scoped Classical Pointwise
namespace Green51QuotientExamples
local notation "F" => ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

/-- Adjoining a common fifth label transfers the known triple packing to pairs. -/
theorem pair_sum_inj (A : Finset G) (large : 5 ≤ A.card)
    (no : ¬∃ W : Submodule F G, finrank F W=3 ∧ ∀ w∈W,w∈A+A) :
    Set.InjOn (fun U:Finset G => ∑ u∈U,u) ↑(A.powersetCard 2) := by
  intro U hu V hv eq
  obtain ⟨ua, us⟩ := mem_powersetCard.mp hu
  obtain ⟨va, vs⟩ := mem_powersetCard.mp hv
  obtain ⟨z,za,zuv⟩ : ∃ z ∈ A, z ∉ U ∪ V := by
    by_contra! sub
    have h := (card_le_card sub).trans (card_union_le U V)
    omega
  obtain ⟨zu,zv⟩ := not_or.mp (fun h => zuv (mem_union.mpr h))
  have hit (T : Finset G) (t : T ⊆ A) (size : T.card=2) (fresh : z∉T) :
      insert z T ∈ A.powersetCard 1 ∪ A.powersetCard 3 := by
    apply mem_union_right
    exact mem_powersetCard.mpr ⟨insert_subset za t, by rw [card_insert_of_notMem fresh,size]⟩
  have eq' := Green51SparseDimensions.odd_sum_inj A large no (hit U ua us zu) (hit V va vs zv)
    (by simp only [sum_insert zu,sum_insert zv,eq])
  simpa [zu,zv] using congrArg (fun T : Finset G => T.erase z) eq'

/-- With at least five labels and no three-space in the double, the nonzero sums
are in bijection with unordered distinct pairs. -/
theorem count_double (A : Finset G) (large : 5 ≤ A.card)
    (no : ¬∃ W : Submodule F G, finrank F W=3 ∧ ∀ w∈W,w∈A+A) :
    (A+A).card = A.card.choose 2 + 1 := by
  let f := fun T : Finset G => ∑ t∈T,t
  let B := (A.powersetCard 2).image f
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
  have zeroA : (0:G) ∈ A+A := (ZModModule.add_self a) ▸ add_mem_add ha ha
  have repr : ∀ {T : Finset G}, T ∈ A.powersetCard 2 →
      ∃ b ∈ A, ∃ c ∈ A, b ≠ c ∧ f T = b+c := by
    intro T ht
    obtain ⟨sub,two⟩ := mem_powersetCard.mp ht
    obtain ⟨b,c,ne,rfl⟩ := card_eq_two.mp two
    exact ⟨b,sub (mem_insert_self _ _),c,sub (mem_insert_of_mem (mem_singleton_self _)),
      ne,by simp [f,ne]⟩
  have fresh : (0:G) ∉ B := by
    intro h
    obtain ⟨T,ht,eq⟩ := mem_image.mp h
    obtain ⟨b,_,c,_,ne,pair⟩ := repr ht
    exact ne (add_right_cancel (pair.symm.trans (eq.trans (ZModModule.add_self c).symm)))
  have support : A+A = insert 0 B := by
    ext s; constructor
    · rintro hs
      obtain ⟨b,hb,c,hc,rfl⟩ := mem_add.mp hs
      by_cases eq : b=c
      · simp [eq,ZModModule.add_self]
      · exact mem_insert_of_mem (mem_image.mpr ⟨{b,c},
          mem_powersetCard.mpr ⟨insert_subset hb (singleton_subset_iff.mpr hc),by simp [eq]⟩,by simp [f,eq]⟩)
    · intro hs
      rcases mem_insert.mp hs with rfl | h
      · exact zeroA
      · obtain ⟨T,ht,rfl⟩ := mem_image.mp h
        obtain ⟨b,hb,c,hc,_,eq⟩ := repr ht
        exact eq ▸ add_mem_add hb hc
  rw [support,card_insert_of_notMem fresh]
  change ((A.powersetCard 2).image f).card + 1 = _
  rw [card_image_iff.mpr (pair_sum_inj A large no),card_powersetCard]

end Green51QuotientExamples
#print axioms Green51QuotientExamples.pair_sum_inj
#print axioms Green51QuotientExamples.count_double
