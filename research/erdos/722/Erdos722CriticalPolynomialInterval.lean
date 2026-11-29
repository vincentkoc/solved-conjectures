import Erdos722CriticalSeedCost

/-! Growing exact intersection intervals at the critical block size, including partial labellings. -/
namespace Erdos722.CriticalPrescriptions
open Finset Equiv GlobalOverlap PrescribedPacking
noncomputable section

theorem prescribed_critical_interval {v t : ℕ} {D K : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : K.IsBlockDesign t (2*t)) (ht : 0 < t)
    (U : Finset (Fin v)) (f : Perm (Fin v)) (j : ℕ)
    (budget : seedFactor t*(U.card+j+1)^t < v) :
    ∃ g : Perm (Fin v), (∀ x ∈ U, g x = f x) ∧
      common D K g = (matchedInside D K U f).card+j ∧
      matchedInside D K U f ⊆ sourceHits D K g ∧
      Set.Pairwise (↑(sourceHits D K g \ matchedInside D K U f) : Set (Finset (Fin v))) Disjoint ∧
      ∀ B ∈ sourceHits D K g \ matchedInside D K U f, Disjoint B U := by
  obtain ⟨large,place,room,slack⟩ := seed_cost ht budget
  exact critical_seeded_spectrum d e ht U f j large place room slack

theorem critical_disjoint_interval {v t : ℕ} {D K : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : K.IsBlockDesign t (2*t)) (ht : 0 < t)
    (j : ℕ) (budget : seedFactor t*(j+1)^t < v) :
    ∃ g : Perm (Fin v), common D K g = j ∧
      Set.Pairwise (↑(D.image (map g.toEmbedding) ∩ K) : Set (Finset (Fin v))) Disjoint := by
  have empty : matchedInside D K ∅ 1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro B mem
    obtain ⟨inside,_⟩ := mem_filter.mp mem
    obtain ⟨inD,sub⟩ := mem_filter.mp inside
    have sz := d.1 B inD
    rw [Finset.subset_empty.mp sub,card_empty] at sz
    omega
  obtain ⟨g,_,count,_,pair,_⟩ := prescribed_critical_interval d e ht ∅ 1 j (by simpa using budget)
  rw [empty,sdiff_empty] at pair
  refine ⟨g,by simpa [empty] using count,?_⟩
  intro A hA B hB ne
  obtain ⟨old,aK⟩ := mem_inter.mp hA
  obtain ⟨C,c,rfl⟩ := mem_image.mp old
  obtain ⟨old,bK⟩ := mem_inter.mp hB
  obtain ⟨F,f,rfl⟩ := mem_image.mp old
  exact (disjoint_map _).mpr (pair (mem_filter.mpr ⟨c,aK⟩) (mem_filter.mpr ⟨f,bK⟩)
    (fun same => ne (congrArg (map g.toEmbedding) same)))

#print axioms prescribed_critical_interval
#print axioms critical_disjoint_interval
end
end Erdos722.CriticalPrescriptions
