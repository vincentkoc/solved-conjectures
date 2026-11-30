import Green18SubgroupCornerTransfer

/-! # Abelian subgroups and bounded commutators -/

namespace Green18CornerSubgroupConsequences

open Finset Fintype

universe u

theorem abelian_subgroups {α : ℝ} (hα : 0<α) :
    ∃ b > (0:ℝ), ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G] (A : Finset (G × G))
      (H : Subgroup G) [Fintype H], IsMulCommutative H → α*(card G:ℝ)^2 ≤ A.card →
      b*(card H:ℝ)*(card G:ℝ)^2 ≤ (Green18.numNaiveCorners A:ℝ) + A.card := by
  obtain ⟨e,b,hb,h⟩ := Green18SubgroupCornerTransfer.subgroup_bound.{u} hα
  refine ⟨b,hb,?_⟩
  intro G _ _ _ A H _ hc hA
  have h1 : commProb H=1 := commProb_eq_one_iff.mpr hc
  simpa only [h1,Rat.cast_one,one_pow,one_mul] using h G A H hA

theorem bounded_commutator {α : ℝ} (hα : 0<α) {K : ℕ} (hK : 0<K) :
    ∃ c > (0:ℝ), ∃ m₀ : ℕ, ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G]
      (A : Finset (G × G)), Nat.card (commutator G) ≤ K → card G ≥ m₀ →
      (A.card:ℝ) ≥ α*(card G:ℝ)^2 → (Green18.numNaiveCorners A:ℝ) ≥ c*(card G:ℝ)^3 := by
  obtain ⟨c,hc,m,law⟩ := Green18PositiveCommutingProbability.uniform.{u} hα
    (show (0:ℝ)<(K:ℝ)⁻¹ by positivity)
  refine ⟨c,hc,m,?_⟩
  intro G _ _ _ A h hm hA
  apply law G A _ hm hA
  have step := inv_anti₀ (show (0:ℚ)<(Nat.card (commutator G):ℚ) by exact_mod_cast Finite.card_pos)
    (show (Nat.card (commutator G):ℚ)≤K by exact_mod_cast h)
  simpa only [Rat.cast_inv,Rat.cast_natCast] using
    (Rat.cast_le (K := ℝ)).mpr (step.trans (inv_card_commutator_le_commProb G))

end Green18CornerSubgroupConsequences

#print axioms Green18CornerSubgroupConsequences.abelian_subgroups
#print axioms Green18CornerSubgroupConsequences.bounded_commutator
