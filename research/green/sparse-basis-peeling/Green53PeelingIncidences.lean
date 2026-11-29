import Green53SparseRowRanks

/-! # A large set of light inputs in every remaining domain -/

open scoped Pointwise

namespace Green53ThinBasisPeeling
open Finset Green53SparseFrameReadings
open scoped Classical
variable {E J : Type*} [Fintype E] [Fintype J]

noncomputable def localEdges (S : E → Finset J) (U : Finset J) (j : J) : Finset E :=
  (internalRows S U).filter fun e => j∈S e

theorem incidence_budget (S : E → Finset J) (U : Finset J) (B K : ℕ)
    (width : ∀ e, (S e).card ≤ B) (mass : (internalRows S U).card ≤ K*U.card) :
    ∑ j∈U,(localEdges S U j).card ≤ (B*K)*U.card := by
  classical
  have swap : ∑ j∈U,(localEdges S U j).card =
      ∑ e∈internalRows S U,(U.filter fun j => j∈S e).card := by
    simp only [localEdges,card_filter]
    rw [sum_comm]
  rw [swap]
  calc
    _ ≤ ∑ _e∈internalRows S U,B := by
      apply sum_le_sum
      intro e _
      exact (card_le_card (show U.filter (fun j => j∈S e) ⊆ S e from fun j h => (mem_filter.mp h).2)).trans (width e)
    _ = B*(internalRows S U).card := by simp [Nat.mul_comm]
    _ ≤ B*(K*U.card) := Nat.mul_le_mul_left _ mass
    _ = _ := by ring

noncomputable def light (S : E → Finset J) (U : Finset J) (N : ℕ) : Finset J :=
  U.filter fun j => (localEdges S U j).card ≤ 2*N

theorem half_light (S : E → Finset J) (U : Finset J) (N : ℕ)
    (budget : ∑ j∈U,(localEdges S U j).card ≤ N*U.card) :
    U.card ≤ 2*(light S U N).card := by
  classical
  let G := light S U N
  let H := U \ G
  have inc : G⊆U := filter_subset _ _
  have split : H.card+G.card=U.card := card_sdiff_add_card_eq_card inc
  have pay : (2*N+1)*H.card ≤ N*U.card := by
    calc
      _ = ∑ _j∈H,(2*N+1) := by simp [Nat.mul_comm]
      _ ≤ ∑ j∈H,(localEdges S U j).card := by
        apply sum_le_sum
        intro j hj
        have notg := (mem_sdiff.mp hj).2
        have notle : ¬(localEdges S U j).card ≤ 2*N := fun le => notg (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,le⟩)
        omega
      _ ≤ ∑ j∈U,(localEdges S U j).card := sum_le_sum_of_subset (sdiff_subset)
      _ ≤ _ := budget
  change U.card ≤ 2*G.card
  by_contra! bad
  have too : U.card ≤ 2*H.card := by omega
  have paid := pay.trans (Nat.mul_le_mul_left N too)
  have eq : (2*N+1)*H.card=N*(2*H.card)+H.card := by ring
  rw [eq] at paid
  omega
end Green53ThinBasisPeeling

#print axioms Green53ThinBasisPeeling.localEdges
#print axioms Green53ThinBasisPeeling.incidence_budget
#print axioms Green53ThinBasisPeeling.light
#print axioms Green53ThinBasisPeeling.half_light
