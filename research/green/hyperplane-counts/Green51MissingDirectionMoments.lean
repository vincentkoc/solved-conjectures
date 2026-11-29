import Green51FiniteEventMoments
import Green51TripleMissing

/-! # The first three inclusion-exclusion sums -/

open scoped Pointwise

namespace Green51DirectionCounts
open Finset Green51EventCounts
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G] [Fintype G]

def dirs (G : Type*) [Zero G] [Fintype G] [DecidableEq G] := (univ : Finset G).erase 0

noncomputable def moment (G : Type*) [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    (j : ℕ) : ℕ :=
  total (dirs G) univ (fun u (B : Finset G) => u ∉ B+B) j

theorem first (q : ℕ) (sz : Fintype.card G = 8*q) :
    moment G 1 = (dirs G).card * 3^(4*q) := by
  classical
  have localCount (T : Finset G) (hT : T ∈ (dirs G).powersetCard 1) :
      (univ.filter (fun B : Finset G => ∀ i ∈ T, i ∉ B+B)).card = 3^(4*q) := by
    obtain ⟨sub,ct⟩ := mem_powersetCard.mp hT
    obtain ⟨u,rfl⟩ := card_eq_one.mp ct
    have hu := (mem_erase.mp (sub (mem_singleton_self _))).1
    obtain ⟨w,eq,count⟩ := one_missing hu
    have ew : w=4*q := by omega
    simpa [ew] using count
  calc
    _ = ∑ _T ∈ (dirs G).powersetCard 1, 3^(4*q) := by
      unfold moment total
      apply sum_congr rfl
      intro T hT
      convert localCount T hT using 2 <;> ext B <;> simp
    _ = _ := by simp

theorem second (q : ℕ) (sz : Fintype.card G = 8*q) :
    moment G 2 = (dirs G).card.choose 2 * 7^(2*q) := by
  classical
  have localCount (T : Finset G) (hT : T ∈ (dirs G).powersetCard 2) :
      (univ.filter (fun B : Finset G => ∀ i ∈ T, i ∉ B+B)).card = 7^(2*q) := by
    obtain ⟨sub,ct⟩ := mem_powersetCard.mp hT
    obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp ct
    have hu := (mem_erase.mp (sub (mem_insert_self _ _))).1
    have hv := (mem_erase.mp (sub (mem_insert_of_mem (mem_singleton_self _)))).1
    obtain ⟨w,eq,count⟩ := two_missing hu hv ne
    have ew : w=2*q := by omega
    simpa [ew] using count
  calc
    _ = ∑ _T ∈ (dirs G).powersetCard 2, 7^(2*q) := by
      unfold moment total
      apply sum_congr rfl
      intro T hT
      convert localCount T hT using 2 <;> ext B <;> simp
    _ = _ := by simp

theorem third (q : ℕ) (sz : Fintype.card G = 8*q) :
    moment G 3 ≤ (dirs G).card.choose 3 * 35^q := by
  classical
  have localCount (T : Finset G) (hT : T ∈ (dirs G).powersetCard 3) :
      (univ.filter (fun B : Finset G => ∀ i ∈ T, i ∉ B+B)).card ≤ 35^q := by
    obtain ⟨sub,ct⟩ := mem_powersetCard.mp hT
    obtain ⟨u,v,z,h₁,h₂,h₃,rfl⟩ := card_eq_three.mp ct
    have hu := (mem_erase.mp (sub (mem_insert_self _ _))).1
    have hv := (mem_erase.mp (sub (mem_insert_of_mem (mem_insert_self _ _)))).1
    have hz := (mem_erase.mp (sub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))).1
    simpa using three_missing hu hv hz h₁ h₂ h₃ q sz
  calc
    _ ≤ ∑ _T ∈ (dirs G).powersetCard 3, 35^q := by
      unfold moment total
      apply sum_le_sum
      intro T hT
      convert localCount T hT using 2 <;> ext B <;> simp
    _ = _ := by simp

end Green51DirectionCounts

#print axioms Green51DirectionCounts.dirs
#print axioms Green51DirectionCounts.moment
#print axioms Green51DirectionCounts.first
#print axioms Green51DirectionCounts.second
#print axioms Green51DirectionCounts.third
