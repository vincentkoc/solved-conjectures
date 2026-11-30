import Green39GrowingCatalogue
import Green39CyclicAffineCatalogue

/-! # Explicit probability bound for a growing cyclic affine cover -/

open Filter Topology Real Finset Green39GrowingCatalogue Green39CyclicAffineCatalogue
open Green39CatalogueTails Green39IndependentSliceProbability
open scoped Classical

namespace Green39CountingAffineCovers

noncomputable def complete (p c : ℕ) [NeZero p] (A : Finset (ZMod p)) : Prop :=
  ∃ s : Shape p c, holes (transforms s) A = 0

theorem cover_probability {p c k : ℕ} [NeZero p] (cp : 0<c) (large : 12*(c+1)^2≤k)
    (room : k^2 ≤ p) :
    chance (complete p c) k ≤ (p:ℝ)^(2*c)*exp (-(exp (-(c:ℝ)-1)^2/(32*c^2))*k) := by
  classical
  have order : k^2 ≤ Fintype.card (ZMod p) := by simpa using room
  have tail := finite_bound cp (univ : Finset (Shape p c)) transforms large order
  have sub : chance (complete p c) k ≤ chance (fun A => ∃ s ∈ (univ : Finset (Shape p c)),
    holes (transforms s) A ≤ exp (-(c:ℝ)-1)*Fintype.card (ZMod p)/4) k := by
    unfold chance
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr (card_le_card ?_)
    intro A h
    obtain ⟨size,s,eq⟩ := Green39SliceExtensions.mem_good.mp h
    refine Green39SliceExtensions.mem_good.mpr ⟨size,s,mem_univ _,?_⟩
    rw [eq];positivity
  refine sub.trans (tail.trans ?_)
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  simp only [card_univ]
  exact_mod_cast number_shapes p c

#print axioms cover_probability

end Green39CountingAffineCovers
