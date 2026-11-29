import Erdos722VanishingSupportError

/-! Every pair has a common block under each carrier-preserving permutation. -/
namespace Erdos722.BlockRefinements
open Finset Filter Real Equiv Erdos722.RefinementPacking
noncomputable section

theorem uniform_carrier_overlap (d a : ℕ) (hd : 32≤d) (ha : 1≤a) (ak : a≤tiltRank d) :
    let q := 4^d
    let v := q^2+1
    let C : ℝ := (q-2).choose 2
    ∃ (A : Finset (Finset (Fin v))) (F : Finset (Finset (Finset (Fin v)))),
      A.IsBlockDesign 3 (q+1) ∧ (∀ H∈F,H.IsBlockDesign 3 5) ∧
      2^(16*a*d*q^2)≤F.card ∧
      (∀ H∈F,∀ K∈F,H≠K → ∀ g : Perm (Fin v),
        ((H∩relabel g K).card:ℝ)<tiltedOverlap d (tiltRank d) a*H.card ∧
        (relabel g A=A → (1-lowerError q d a)*(H.card/C)<((H∩relabel g K).card:ℝ) ∧
                           (H∩relabel g K).Nonempty)) ∧
      (∀ H∈F,∀ K∈F,H≠K → (1-lowerError q d a)*(H.card/C)<((H∩K).card:ℝ)) := by
  obtain ⟨A,F,master,proper,many,_,pairs⟩ := ranked_two_sided_steiner d a hd ha ak
  let q := 4^d
  let v := q^2+1
  let C : ℝ := (q-2).choose 2
  have eps := lower_error_half hd ak
  have one : 0≤1-lowerError q d a := by linarith
  have nonneg (H : Finset (Finset (Fin v))) : 0≤(1-lowerError q d a)*(H.card/C) :=
    mul_nonneg one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have unchanged (X : Finset (Finset (Fin v))) : relabel (Equiv.refl _) X=X := by
    ext B;simp [relabel]
  refine ⟨A,F,master,fun H h => (proper H h).1,many,?_,?_⟩
  · intro H h K k' ne g
    obtain ⟨_,upper,lower⟩ := pairs H h K k' ne g
    refine ⟨upper,fun hg => ⟨lower hg,card_pos.mp ?_⟩⟩
    exact_mod_cast (nonneg H).trans_lt (lower hg)
  · intro H h K k' ne
    have bound := (pairs H h K k' ne (Equiv.refl _)).2.2 (unchanged A)
    exact (congrArg (fun X => (1-lowerError q d a)*(H.card/C)<((H∩X).card:ℝ)) (unchanged K)).mp bound

#print axioms uniform_carrier_overlap
end
end Erdos722.BlockRefinements