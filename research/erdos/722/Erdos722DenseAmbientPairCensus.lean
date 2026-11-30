import Erdos722RegularPairTargets

/-! The orbit of an ordered pair of disjoint `k`-sets has an exact size on
an arbitrary finite point set, including after deleting exposed points. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv OddRegularPoisson
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem disjoint_pair_census (k : ℕ) :
    (ambientPairs X k).card = (Fintype.card X).choose k * (Fintype.card X-k).choose k := by
  let K := (univ : Finset X).powersetCard k
  have maps : ∀ z∈ambientPairs X k, z.1∈K := fun z h =>
    mem_powersetCard.mpr ⟨subset_univ _, (mem_ambientPairs.mp h).1⟩
  have row (A : Finset X) (hA : A∈K) :
      ((ambientPairs X k).filter (fun z => z.1=A)).card = (Fintype.card X-k).choose k := by
    have ka := (mem_powersetCard.mp hA).2
    let addFirst : Finset X ↪ (Finset X × Finset X) := ⟨fun B => (A,B),fun _ _ eq => congrArg Prod.snd eq⟩
    have eq : (ambientPairs X k).filter (fun z => z.1=A) = (Aᶜ.powersetCard k).map addFirst := by
      ext z
      constructor
      · intro hz
        obtain ⟨h,first⟩ := mem_filter.mp hz
        obtain ⟨_,b,sep⟩ := mem_ambientPairs.mp h
        refine mem_map.mpr ⟨z.2, mem_powersetCard.mpr ⟨?_,b⟩, Prod.ext first.symm rfl⟩
        intro x hx
        exact mem_compl.mpr (fun hA => (disjoint_left.mp sep) (first ▸ hA) hx)
      · intro h
        obtain ⟨B,hb,rfl⟩ := mem_map.mp h
        obtain ⟨outside,kb⟩ := mem_powersetCard.mp hb
        refine mem_filter.mpr ⟨mem_ambientPairs.mpr ⟨ka,kb,disjoint_left.mpr ?_⟩,rfl⟩
        exact fun _ ha hb => (mem_compl.mp (outside hb)) ha
    rw [eq,card_map,card_powersetCard,card_compl,ka]
  rw [card_eq_sum_card_fiberwise maps]
  calc
    _ = ∑ _A∈K, (Fintype.card X-k).choose k := sum_congr rfl row
    _ = _ := by simp [K]

#print axioms disjoint_pair_census
end
end Erdos722.DenseRegularCollisions
