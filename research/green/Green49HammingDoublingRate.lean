import Green49BallBudgetRates
import Green51HammingBallCosets

/-! # The actual doubling constant in the binary Hamming-ball family -/

open Finset Filter Real
open scoped Classical Topology Pointwise
namespace Green49HammingDoublingRate

open Green49CosetInformationSets Green49BallCoordinateSections Green49BallWeightProfile
open Green49OutsideShellProfile Green49BinomialModeBounds Green49EntropyVolumeLimits

theorem same_ball (n r : ℕ) : ball n r = Green50Sharp.ball n r := by
  ext x
  constructor
  · intro h
    apply mem_filter.mpr
    exact ⟨mem_univ _, (weight_card x) ▸ (mem_filter.mp h).2⟩
  · intro h
    apply mem_filter.mpr
    exact ⟨mem_univ _, (weight_card x).symm ▸ (mem_filter.mp h).2⟩

/-- The notebook's signed ball-doubling identity applies on the pinned Green 49 ambient type. -/
theorem double (n r : ℕ) : ball n r+ball n r = ball n (2*r) := by
  rw [same_ball,same_ball,Green51TopLayers.ball_double]

noncomputable def doubling (n r : ℕ) := ((ball n r+ball n r).card:ℝ)/(ball n r).card

theorem size_ratio (n r : ℕ) : doubling n r = (volume n (2*r):ℝ)/volume n r := by
  simp only [doubling,double,ball_count]

theorem doubling_ge_one (n r : ℕ) : 1 ≤ doubling n r := by
  rw [size_ratio,le_div_iff₀ (by exact_mod_cast volume_pos n r : (0:ℝ)<volume n r),one_mul]
  exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg
    (range_mono (by omega : r+1≤2*r+1)) (f := fun j => n.choose j) (by intros; omega)

theorem rate (R : ℕ → ℕ) {p : ℝ} (pp : 0<p) (ph : p<1/4)
    (radius : Tendsto (fun n => (R n:ℝ)/n) atTop (𝓝 p)) :
    Tendsto (fun n => log (doubling n (R n))/n) atTop (𝓝 (binEntropy (2*p)-binEntropy p)) := by
  have dbl : Tendsto (fun n : ℕ => ((2*R n:ℕ):ℝ)/n) atTop (𝓝 (2*p)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using radius.const_mul 2
  have a := volume_rate id (fun n => 2*R n) (by linarith : 0<2*p) (by linarith) tendsto_id dbl
  have b := volume_rate id R pp (by linarith) tendsto_id radius
  apply (a.sub b).congr
  intro n
  rw [size_ratio,log_div (by exact_mod_cast (volume_pos n (2*R n)).ne')
    (by exact_mod_cast (volume_pos n (R n)).ne'),sub_div]
  rfl

end Green49HammingDoublingRate

#print axioms Green49HammingDoublingRate.double
#print axioms Green49HammingDoublingRate.rate
