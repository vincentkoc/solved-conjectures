import Green33RecoveryLayers
import Green33PointLiftEntropy

/-! The exact rarity exponent under independent shifts of entire occupied layers. -/
open Finset Filter Green33KernelLaw Green33TranslateOverlap
open scoped Topology Pointwise
namespace Green33LiftRecovery
variable {ι : Type*} {l : Filter ι}

theorem zero_occupied {n m : ℕ+} (π : ZMod n →+ ZMod m) (T : Finset (ZMod n)) (h : ℕ)
    (bound : (T+T)ᶜ.card≤h) : (0 : T.image π → π.ker)∈occupiedPhases π T h :=
  mem_filter.mpr ⟨mem_univ _,zero_phase π T h bound⟩

theorem occupancy_ratio (n m : ι → ℕ+) (T : ∀ i,Finset (ZMod (n i)))
    (π : ∀ i,ZMod (n i) →+ ZMod (m i)) (K : ℕ) (degree : ∀ i,Fintype.card (π i).ker=K)
    (grow : Tendsto (fun i => (n i).val) l atTop)
    (crit : Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2)))
    (dense : Tendsto (fun i => ((T i+T i).card : ℝ)/(n i : ℝ)) l (𝓝 1)) :
    Tendsto (fun i => (((T i).image (π i)).card : ℝ)/(T i).card) l (𝓝 1) := by
  have trim := trim_limit n m T π K (fun i => (degree i).le) grow crit dense
  have gap : Tendsto (fun i => (((T i).card-((T i).image (π i)).card : ℕ):ℝ)/Real.sqrt (n i)) l (𝓝 0) := by
    apply squeeze_zero (fun i => by positivity) _ trim
    intro i
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact_mod_cast (inactive_card (π i) (T i)) ▸ projected_deficit (π i) (T i)
  have ratio := (crit.sub gap).div crit (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  rw [sub_zero,div_self (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))] at ratio
  apply ratio.congr
  intro i
  have root : 0<Real.sqrt (n i) := Real.sqrt_pos.mpr (by exact_mod_cast (n i).property)
  change (_/Real.sqrt (n i)-_/Real.sqrt (n i))/(_/Real.sqrt (n i))=_
  rw [←sub_div,div_div_div_cancel_right₀ root.ne',Nat.cast_sub card_image_le]
  ring

theorem layer_probability_rate (n m : ι → ℕ+) (T : ∀ i,Finset (ZMod (n i)))
    (π : ∀ i,ZMod (n i) →+ ZMod (m i)) (onto : ∀ i,Function.Surjective (π i))
    (K : ℕ) (degree : ∀ i,Fintype.card (π i).ker=K) (h : ι → ℕ)
    (grow : Tendsto (fun i => (n i).val) l atTop)
    (crit : Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2)))
    (dense : Tendsto (fun i => ((T i+T i).card : ℝ)/(n i : ℝ)) l (𝓝 1))
    (err : Tendsto (fun i => (h i : ℝ)/(n i : ℝ)) l (𝓝 0))
    (possible : ∀ᶠ i in l,(occupiedPhases (π i) (T i) (h i)).Nonempty) :
    Tendsto (fun i => Real.log (layerProbability (π i) (T i) (h i))/(T i).card) l (𝓝 (-Real.log K)) := by
  have upper := point_entropy n m T π onto K degree h grow crit dense err
  have small : Tendsto (fun i => Real.log ((occupiedPhases (π i) (T i) (h i)).card:ℝ)/(T i).card) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · exact Eventually.of_forall fun i => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    · filter_upwards [possible] with i yes
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Real.log_le_log (by exact_mod_cast card_pos.mpr yes)
      exact_mod_cast occupied_le_points (π i) (T i) (h i)
  have rate := small.sub ((occupancy_ratio n m T π K degree grow crit dense).mul_const (Real.log K))
  rw [one_mul,zero_sub] at rate
  apply rate.congr'
  filter_upwards [possible] with i yes
  have p : (0:ℝ)<(occupiedPhases (π i) (T i) (h i)).card := by exact_mod_cast card_pos.mpr yes
  rw [layer_probability_eq,Real.log_div p.ne' (by positivity),Real.log_pow,degree]
  ring
#print axioms occupancy_ratio
#print axioms layer_probability_rate
end Green33LiftRecovery
