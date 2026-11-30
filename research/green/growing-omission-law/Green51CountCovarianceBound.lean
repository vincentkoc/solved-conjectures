import Green51MonotoneSubsetCovariance
import Green51SubsetCovarianceLinearity

/-! # Controlling a bounded subset test by covariance with the count -/

open scoped Pointwise

namespace Green51GrowingOmissionLaw
open Finset
open scoped Classical
variable {X Y : Type*}

theorem count_dominates (d : Finset Y → ℝ) (hd : ∀ B, |d B|≤1) :
    Monotone (fun B => 2*(B.card:ℝ)+d B) := by
  intro B C h
  by_cases he : B=C
  · simp [he]
  · have hc : (B.card:ℝ)+1≤C.card := by
      exact_mod_cast Nat.succ_le_of_lt (card_lt_card (ssubset_of_subset_of_ne h he))
    linarith [(abs_le.mp (hd B)).2,(abs_le.mp (hd C)).1]

theorem bounded_covariance [DecidableEq X] {p : ℝ} (lo : 0≤p) (hi : p≤1)
    (S : Finset X) (f : Finset X → ℝ) (hf : Antitone f)
    (W : Finset X → Finset Y) (hw : Antitone W) (d : Finset Y → ℝ) (hd : ∀ B, |d B|≤1) :
    |cov p S f (fun A => d (W A))|≤2*cov p S f (fun A => ((W A).card:ℝ)) := by
  have pos (k : ℝ) (hk : |k|=1) :
      0≤cov p S f (fun A => 2*((W A).card:ℝ)+k*d (W A)) := by
    apply sub_nonneg.mpr
    apply decreasing_covariance lo hi S f _ hf
    have hm := count_dominates (fun B => k*d B) (fun B => by simpa [abs_mul,hk] using hd B)
    exact hm.comp_antitone hw
  have pp := pos 1 (by norm_num)
  have nn := pos (-1) (by norm_num)
  rw [cov_mix] at pp nn
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Green51GrowingOmissionLaw

#print axioms Green51GrowingOmissionLaw.count_dominates
#print axioms Green51GrowingOmissionLaw.bounded_covariance
