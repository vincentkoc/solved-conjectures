import Green51TwoHyperplanes
import Green51FiniteEventMoments

/-! # Counting nonsumsets across nonzero forms -/

open scoped Pointwise

namespace Green51HyperplaneForms
open Finset Green51EventCounts
open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

def incident (l : G →ₗ[F] F) (S : Finset G) : Prop := plane l ⊆ S ∧ ¬∃ A : Finset G, A+A=S
noncomputable def bad (l : G →ₗ[F] F) : Finset (Finset G) := univ.filter (incident l)
noncomputable def among (D : Finset (G →ₗ[F] F)) : Finset (Finset G) :=
  univ.filter fun S => ∃ l∈D, incident l S

theorem pair_family {l m : G →ₗ[F] F} (pl : l≠0) (pm : m≠0) (diff : l≠m) :
    univ.filter (fun S : Finset G => incident l S ∧ incident m S) = {plane l ∪ plane m} := by
  classical
  ext S
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨⟨hl,noRoot⟩,hm⟩
    exact (two_planes pl pm diff S (union_subset hl hm.1)).1 noRoot
  · rintro rfl
    have miss := (two_planes pl pm diff _ (Subset.refl _)).2 rfl
    exact ⟨⟨subset_union_left,miss⟩,⟨subset_union_right,miss⟩⟩

theorem second_incidence (D : Finset (G →ₗ[F] F)) (pos : ∀l∈D, l≠0) :
    total D univ incident 2 = D.card.choose 2 := by
  classical
  calc
    _ = ∑ _T ∈ D.powersetCard 2, 1 := by
      unfold total
      apply sum_congr rfl
      intro T hT
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hT
      obtain ⟨l,m,diff,rfl⟩ := card_eq_two.mp card
      have h := pair_family (pos _ (sub (mem_insert_self ..))) (pos _ (sub (mem_insert_of_mem (mem_singleton_self _)))) diff
      have eq : univ.filter (fun S : Finset G => ∀ i∈({l,m} : Finset _), incident i S) = {plane l ∪ plane m} := by
        rw [←h]
        ext S
        simp
      convert congrArg Finset.card eq using 1
      congr 1
    _ = _ := by simp

theorem third_incidence (D : Finset (G →ₗ[F] F)) (pos : ∀l∈D, l≠0) :
    total D univ incident 3 = 0 := by
  classical
  unfold total
  apply sum_eq_zero
  intro T hT
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hT
  obtain ⟨l,m,k,lm,lk,mk,rfl⟩ := card_eq_three.mp card
  have pl := pos _ (sub (mem_insert_self ..))
  have pm := pos _ (sub (mem_insert_of_mem (mem_insert_self ..)))
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro S hs
  have all := (mem_filter.mp hs).2
  obtain ⟨hl,noRoot⟩ := all l (mem_insert_self ..)
  have hm := (all m (mem_insert_of_mem (mem_insert_self ..))).1
  have hk := (all k (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).1
  exact third_plane pl pm lk mk (((two_planes pl pm lm S (union_subset hl hm)).1 noRoot) ▸ hk)

theorem count_among (D : Finset (G →ₗ[F] F)) (pos : ∀l∈D, l≠0) (e : ℕ)
    (same : ∀ l∈D, (bad l).card=e) :
    (among D).card + D.card.choose 2 = D.card * e := by
  classical
  have event : exceptional D univ incident = (among D).card := by
    unfold exceptional among
    congr 1
    ext S
    simp [hits,Finset.Nonempty]
  have first : total D univ incident 1 = D.card * e := by
    calc
      _ = ∑ _T ∈ D.powersetCard 1, e := by
        unfold total
        apply sum_congr rfl
        intro T hT
        obtain ⟨sub,card⟩ := mem_powersetCard.mp hT
        obtain ⟨l,rfl⟩ := card_eq_one.mp card
        rw [← same l (sub (mem_singleton_self _))]
        unfold bad
        congr 1
        ext S
        simp
      _ = _ := by simp
  have h := short_bonferroni D univ incident
  rw [event,first,second_incidence D pos,third_incidence D pos,add_zero] at h
  exact le_antisymm h.2 h.1

end Green51HyperplaneForms

#print axioms Green51HyperplaneForms.incident
#print axioms Green51HyperplaneForms.bad
#print axioms Green51HyperplaneForms.among
#print axioms Green51HyperplaneForms.pair_family
#print axioms Green51HyperplaneForms.second_incidence
#print axioms Green51HyperplaneForms.third_incidence
#print axioms Green51HyperplaneForms.count_among
