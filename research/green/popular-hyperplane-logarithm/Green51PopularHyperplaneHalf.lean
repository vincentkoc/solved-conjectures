import Green51HalfDensityEdgeCounts

/-! # A popular linear hyperplane at the sharp half-density scale -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51GirthFrame Green53ParityThreshold Module
open scoped Classical
namespace Green51PopularHyperplanes

theorem finite_hyperplane {n m : ℕ} (A : Finset (Cube n)) (half : 2^n ≤ 2*A.card)
    (small : 2*(n+1)*m < 2^n) :
    ∃ H : Submodule F (Cube n), (H : Set (Cube n)) ⊆ ↑(frequent A m) ∧ n ≤ finrank F H+1 := by
  let D := (frequent A m)ᶜ
  rcases choose_circuit D with ⟨f,works⟩ | ⟨C,circuit⟩
  · refine ⟨f.ker,?_,?_⟩
    · intro z hz
      by_contra missing
      have one := works z (mem_compl.mpr missing)
      exact zero_ne_one (LinearMap.mem_ker.mp hz ▸ one)
    · have rank := f.finrank_range_add_finrank_ker
      have cap := Submodule.finrank_le f.range
      rw [finrank_self] at cap
      rw [finrank_fin_fun] at rank
      omega
  · obtain ⟨u,hu⟩ := circuit.2.1
    obtain ⟨p,hp⟩ : C.Nonempty := card_pos.mp (by omega)
    have ind := independent_erase circuit hp
    have rank : (C.erase p).card ≤ finrank F (Cube n) := by
      rw [← finrank_span_finset_eq_card ind]
      exact Submodule.finrank_le _
    have cap : C.card ≤ n+1 := by
      rw [card_erase_of_mem hp] at rank
      change _ ≤ finrank F (Fin n → F) at rank
      rw [finrank_fin_fun] at rank
      omega
    have odd := odd_pairs A C half circuit.2.1 circuit.2.2.1
    have bound : ∑ d ∈ C,(representatives A d).card ≤ C.card*m := by
      calc _ ≤ ∑ _ ∈ C,m := sum_le_sum fun d hd => by
                have h := circuit.1 hd
                simpa [D,frequent] using h
           _ = _ := by simp
    have h := Nat.mul_le_mul_left 2 (bound.trans (Nat.mul_le_mul_right m cap))
    rw [Nat.mul_assoc] at small
    omega

end Green51PopularHyperplanes

#print axioms Green51PopularHyperplanes.finite_hyperplane
