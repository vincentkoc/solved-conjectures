import Green51LayerSupportDistances

/-! # Intersecting stars that avoid every pair of points -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51ShellCompletions
variable {J : Type*} [Fintype J] [DecidableEq J]

def starLayer (k : ℕ) (e : J) : Finset (Finset J) :=
  (univ.powersetCard k).filter fun S => e ∈ S

def repaired (k : ℕ) (e : J) (E : Finset (Finset J)) : Finset (Finset J) :=
  E ∪ ((starLayer k e).filter fun S => ∀ U ∈ E,(U ∩ S).Nonempty)

theorem star_properties {k : ℕ} (size : Fintype.card J = 2 * k + 1) (hk : 4 ≤ k)
    (e : J) (E : Finset (Finset J)) (few : E.card ≤ 3) (pure : ∀ S ∈ E,S.card = k)
    (noCentre : ∀ S ∈ E,e ∉ S) (overlap : ∀ S ∈ E,∀ T ∈ E,(S ∩ T).Nonempty)
    (avoidOne : ∀ i : J,∃ S ∈ E,i ∉ S) :
    (∀ S ∈ repaired k e E,S.card = k) ∧
    (∀ S ∈ repaired k e E,∀ T ∈ repaired k e E,(S ∩ T).Nonempty) ∧
    (∀ Q : Finset J,Q.card = 2 → ∃ S ∈ repaired k e E,Disjoint S Q) := by
  classical
  have star (S : Finset J) : S ∈ starLayer k e ↔ S.card = k ∧ e ∈ S := by simp [starLayer]
  refine ⟨?_,?_,?_⟩
  · intro S hs
    rcases mem_union.mp hs with h | h
    · exact pure S h
    · exact ((star S).mp (mem_filter.mp h).1).1
  · intro S hs T ht
    rcases mem_union.mp hs with hs | hs <;> rcases mem_union.mp ht with ht | ht
    · exact overlap _ hs _ ht
    · exact (mem_filter.mp ht).2 _ hs
    · simpa [inter_comm] using (mem_filter.mp hs).2 _ ht
    · exact ⟨e,mem_inter.mpr ⟨((star S).mp (mem_filter.mp hs).1).2,((star T).mp (mem_filter.mp ht).1).2⟩⟩
  · intro Q hq
    by_cases he : e ∈ Q
    · have one : (Q.erase e).card = 1 := by rw [card_erase_of_mem he,hq]
      obtain ⟨i,hi⟩ := card_eq_one.mp one
      obtain ⟨S,hS,skip⟩ := avoidOne i
      refine ⟨S,mem_union_left _ hS,disjoint_left.mpr ?_⟩
      intro j hj hQ
      by_cases h : j = e
      · exact noCentre _ hS (h ▸ hj)
      · have ji : j ∈ Q.erase e := mem_erase.mpr ⟨h,hQ⟩
        rw [hi,mem_singleton] at ji
        exact skip (ji ▸ hj)
    · have test (S : Finset J) (hs : S ∈ E) : ∃ i ∈ S,i ∉ Q := by
        by_contra! no
        have c := card_le_card no
        have p := pure S hs
        omega
      let pick (S : Finset J) : J := if hs : S ∈ E then (test S hs).choose else e
      have valid (S : Finset J) (hs : S ∈ E) : pick S ∈ S ∧ pick S ∉ Q := by
        simpa [pick,hs] using (test S hs).choose_spec
      let B := insert e (E.image pick)
      have cap : B.card ≤ k := by
        have a := card_insert_le e (E.image pick)
        have b := card_image_le (s := E) (f := pick)
        dsimp only [B];omega
      have incl : B ⊆ Qᶜ := by
        intro i hi
        rcases mem_insert.mp hi with rfl | h
        · exact mem_compl.mpr he
        · obtain ⟨S,hs,rfl⟩ := mem_image.mp h
          exact mem_compl.mpr (valid S hs).2
      obtain ⟨S,bS,sQ,sk⟩ := exists_subsuperset_card_eq incl cap (by rw [card_compl,size,hq];omega)
      refine ⟨S,mem_union_right _ (mem_filter.mpr ⟨(star S).mpr ⟨sk,bS (mem_insert_self ..)⟩,?_⟩),
        disjoint_left.mpr (fun i hi => mem_compl.mp (sQ hi))⟩
      intro U hu
      exact ⟨pick U,mem_inter.mpr ⟨(valid U hu).1,bS (mem_insert_of_mem (mem_image_of_mem pick hu))⟩⟩

end Green51ShellCompletions

#print axioms Green51ShellCompletions.starLayer
#print axioms Green51ShellCompletions.repaired
#print axioms Green51ShellCompletions.star_properties
