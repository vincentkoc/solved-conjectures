import Erdos722CarrierMatchingMoments

/-! # A tail estimate for full-design overlap from small matching colours -/
namespace Erdos722.BlockRefinements.Model
open Finset Equiv Real
noncomputable section
variable {V C : Type*} [DecidableEq V] [Fintype C] [Nonempty C] [DecidableEq C]
variable {t k m : ℕ} (M : Model V t k m)

theorem partition_tail (c : Finset (Fin m) → C) {s u L : ℕ} (ks : k≤s)
    (room : k*u+s≤m)
    (shape : ∀ i,let S := M.pattern.filter fun B => c B=i
                 S.card≤u ∧ (S:Set (Finset (Fin m))).PairwiseDisjoint id)
    {T : Finset (Finset V)} (target : T.IsBlockDesign t k) {z : ℝ} (hz : 0≤z)
    (W : Finset M.Word) (big : ∀ w∈W,Fintype.card C*L≤(M.blocks w ∩ T).card) :
    (W.card:ℝ)*(1+z)^L ≤ Fintype.card C*
      (Fintype.card (Perm (Fin m))*(1+z/((s-t).choose (k-t):ℝ))^u)^M.master.card := by
  classical
  let S (i : C) := M.pattern.filter fun B => c B=i
  let Y (i : C) (w : M.Word) := M.matchingScore (S i) T w
  have one : (1:ℝ)≤1+z := le_add_of_nonneg_right hz
  have pos : 0≤1+z := by linarith
  have per (w : M.Word) (hw : w∈W) : (1+z)^L ≤ ∑ i : C,(1+z)^Y i w := by
    have key := big w hw
    rw [M.score_colours c T w] at key
    have ex : ∃ i,L≤Y i w := by
      by_contra! fail
      have h := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ => fail i)
      simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at h
      exact (not_lt_of_ge key) h
    obtain ⟨i,hi⟩ := ex
    exact (pow_le_pow_right₀ one hi).trans
      (single_le_sum (f:=fun i => (1+z)^Y i w) (fun _ _ => pow_nonneg pos _) (mem_univ i))
  let B : ℝ := (Fintype.card (Perm (Fin m))*(1+z/((s-t).choose (k-t):ℝ))^u)^M.master.card
  calc
    _ = ∑ _w∈W,(1+z)^L := by simp
    _ ≤ ∑ w∈W,∑ i : C,(1+z)^Y i w := sum_le_sum per
    _ = ∑ i : C,∑ w∈W,(1+z)^Y i w := sum_comm
    _ ≤ ∑ _i : C,B := by
      refine sum_le_sum fun i _ => ?_
      calc _ ≤ ∑ w : M.Word,(1+z)^Y i w := sum_le_sum_of_subset_of_nonneg (subset_univ W)
               (fun _ _ _ => pow_nonneg pos _)
           _ ≤ B := M.matching_word_moment (S i) (filter_subset ..) (shape i).2 ks (shape i).1 room target hz
    _ = _ := by simp [B]

#print axioms partition_tail
end
end Erdos722.BlockRefinements.Model
