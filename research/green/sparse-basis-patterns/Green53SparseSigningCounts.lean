import Green53BoundedIntegerColumns

/-! # Counting signings of bounded integer readings -/

open scoped Pointwise

namespace Green53SparseFrameReadings
open Finset Green53Threshold
open scoped Classical
variable {J : Type*} [Fintype J] {m : ℕ}

/-- Cost of specifying the central signed readings for one colour class. -/
def signDen (m D n : ℕ) :=
  let q := m*(2*D)
  4*2^(2^q)*(4*(q+1)+1)^q*(n.sqrt+1)^q

def signed_bound (m D : ℕ) := D*(m*(2*D))

noncomputable def weightedScore (a : J → ℤ) (x : J → F) : ℝ := ∑ j, (a j:ℝ)*spin (x j)

theorem transfer_box (a : Fin m → J → ℤ) (D W C : ℕ)
    (bounded : ∀ i j, -(D:ℤ)≤a i j ∧ a i j≤D)
    (cube : ∀ c : Fin (m*(2*D)) → J → F, 2^Fintype.card J ≤ C*(Green53AlignedBallPatterns.slab c W).card) :
    2^Fintype.card J ≤ C*
      (univ.filter fun x : J → F => ∀ i, |weightedScore (a i) x| ≤ ((D*W:ℕ):ℝ)).card := by
  classical
  let q := m*(2*D)
  let e : Fin m × Fin (2*D) ≃ Fin q := finProdFinEquiv
  let c (r : Fin q) (j : J) := thresholdBit D (a (e.symm r).1 j) (e.symm r).2
  have count := cube c
  apply count.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  have good (i : Fin m) (l : Fin (2*D)) :
      |∑ j, spin (thresholdBit D (a i j) l)*spin (x j)| ≤ W := by
    simpa only [c,Equiv.symm_apply_apply] using (mem_filter.mp hx).2 (e (i,l))
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
  have expand : (∑ l : Fin (2*D), ∑ j,spin (thresholdBit D (a i j) l)*spin (x j)) =
      2*weightedScore (a i) x := by
    rw [sum_comm]
    simp only [←sum_mul,threshold_sum D _ (bounded i _).1 (bounded i _).2,mul_assoc,weightedScore,mul_sum]
  have cap : |∑ l : Fin (2*D), ∑ j,spin (thresholdBit D (a i j) l)*spin (x j)| ≤ (2*D:ℕ)*(W:ℝ) := by
    calc
      _ ≤ ∑ l : Fin (2*D), |∑ j,spin (thresholdBit D (a i j) l)*spin (x j)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin (2*D), (W:ℝ) := sum_le_sum fun l _ => good i l
      _ = _ := by simp
  rw [expand,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at cap
  change |weightedScore (a i) x| ≤ ((D*W:ℕ):ℝ)
  push_cast at cap ⊢
  linarith

theorem balanced_integer (a : Fin m → J → ℤ) (D : ℕ)
    (bounded : ∀ i j, -(D:ℤ)≤a i j ∧ a i j≤D) :
    2^Fintype.card J ≤ signDen m D (Fintype.card J)*
      (univ.filter fun x : J → F => ∀ i, |weightedScore (a i) x| ≤ signed_bound m D).card := by
  exact transfer_box a D _ _ bounded (fun c => Green53AlignedGaussianWindows.fixed_width_lower c)
end Green53SparseFrameReadings

#print axioms Green53SparseFrameReadings.signDen
#print axioms Green53SparseFrameReadings.signed_bound
#print axioms Green53SparseFrameReadings.weightedScore
#print axioms Green53SparseFrameReadings.balanced_integer
#print axioms Green53SparseFrameReadings.transfer_box
