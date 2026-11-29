import Green53BalancedPairShear

/-! # Simultaneous half-distance from a centre along a prescribed shift -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements

local notation "F" => ZMod 2

theorem pair_distance {n : ℕ} (z c : Cube n)
    (hit : ∀ k : Fin (n/2), z (first_slot k) ≠ c (first_slot k) ∨ z (second_slot k) ≠ c (second_slot k)) :
    n/2 ≤ hammingDist z c := by
  classical
  let f (k : Fin (n/2)) := if z (first_slot k)=c (first_slot k) then second_slot k else first_slot k
  rw [←Fintype.card_fin (n/2),←card_univ]
  apply card_le_card_of_injOn f
  · intro k _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    dsimp [f]
    split_ifs with ne
    · exact (hit k).resolve_left (fun nh => nh ne)
    · exact ne
  · intro k _ l _ e
    dsimp [f] at e
    split_ifs at e with hk hl hl
    · exact second_injective e
    · exact False.elim (separate_slots _ _ e.symm)
    · exact False.elim (separate_slots _ _ e)
    · exact first_injective e

theorem paired_shift_distance {n : ℕ} (x y c : Cube n)
    (pairs : ∀ k : Fin (n/2), pair_shear n x (second_slot k) =
      c (second_slot k)+c (first_slot k)+1)
    (mixed : ∀ k ∈ mixed_pairs y, pair_shear n x (first_slot k) =
      c (first_slot k)+1+y (first_slot k)) :
    n/2 ≤ hammingDist x c ∧ n/2 ≤ hammingDist (x+y) c := by
  have each (k : Fin (n/2)) :
      (x (first_slot k) ≠ c (first_slot k) ∨ x (second_slot k) ≠ c (second_slot k)) ∧
      ((x+y) (first_slot k) ≠ c (first_slot k) ∨ (x+y) (second_slot k) ≠ c (second_slot k)) := by
    have eqn := pairs k
    rw [shear_second] at eqn
    have other (ne : y (first_slot k)≠y (second_slot k)) := mixed k (mem_filter.mpr ⟨mem_univ _,ne⟩)
    simp only [shear_first] at other
    exact (show ∀ a b d e f g : F, b+a=e+d+1 → (f≠g → a=d+1+f) →
      (a≠d ∨ b≠e) ∧ (a+f≠d ∨ b+g≠e) from by decide) _ _ _ _ _ _ eqn other
  exact ⟨pair_distance _ _ (fun k => (each k).1),pair_distance _ _ (fun k => (each k).2)⟩

end Green53PairedComplements

#print axioms Green53PairedComplements.pair_distance
#print axioms Green53PairedComplements.paired_shift_distance
