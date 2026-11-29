import Green51PuncturedSubspace

/-! # The dimension threshold with positive horizontal dimension -/

namespace Green51FibreGraphs
open Finset
open scoped Pointwise Classical
theorem singleton_pattern (m n : ℕ) (hm : 2 ≤ m) (hn : 0 < n) :
    (∃ A : Finset (Cube n×Cube m), Exact ({0}:Finset (Cube m)) A) ↔ m+2 ≤ n := by
  classical
  constructor
  · rintro ⟨A, ok⟩
    obtain ⟨f, _, onto⟩ := partial_graph ok
    have multi : 1 < Fintype.card (Cube n) := by simp [Cube, Fintype.card_fun, F, one_lt_pow₀, hn.ne']
    letI : Nontrivial (Cube n) := Fintype.one_lt_card_iff_nontrivial.mp multi
    obtain ⟨h, nh⟩ := exists_ne (0 : Cube n)
    have num := Green51FibreBalance.cardinal_room f h nh (onto h nh)
    have wide : m+1 ≤ n := by
      by_contra! bad
      have p := Nat.pow_lt_pow_right (show 1 < 2 by decide) bad
      simp only [Cube, Fintype.card_fun, Fintype.card_fin, ZMod.card, F] at num
      rw [pow_succ] at p
      omega
    by_contra! short
    obtain rfl : n = m+1 := by omega
    exact smaller_impossible _ hm A ok
  · intro room
    obtain ⟨_, _, _, _, _, _, _, all⟩ := sharp_cube_maximum m (by omega) ({0}:Finset (Cube m)) (by simp)
    obtain ⟨A, ok, _, _⟩ := all n ((min_le_right _ _).trans room)
    exact ⟨A, ok⟩

theorem all_patterns (m n : ℕ) (hm : 2 ≤ m) (hn : 0 < n) :
    (∀ R : Finset (Cube m), 0 ∈ R → ∃ A : Finset (Cube n×Cube m), Exact R A) ↔ m+2 ≤ n := by
  constructor
  · intro all; exact (singleton_pattern _ _ hm hn).1 (all {0} (by simp))
  · intro room R rz
    obtain ⟨_, _, _, _, _, _, _, all⟩ := sharp_cube_maximum m (by omega) R rz
    obtain ⟨A, ok, _, _⟩ := all n ((min_le_right _ _).trans room)
    exact ⟨A, ok⟩
end Green51FibreGraphs

#print axioms Green51FibreGraphs.singleton_pattern
#print axioms Green51FibreGraphs.all_patterns
