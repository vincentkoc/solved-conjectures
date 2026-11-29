import ThetaHardyAllHeightTails
import ThetaHardyPrimeBalancedMass

/-! The newly admitted square-root rows contribute only lower-order absolute mass beyond any fixed positive height. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyAllHeightMass
open ThetaHardyThresholdSandwich ThetaHardyLargeRowMass ThetaHardySignedTailMass
open ThetaHardyPrimeExceptionFilter ThetaHardySignedTailCounts

lemma range_size {p : ℕ} {y z : ℝ} (le : y≤z) (pos : 0≤z) :
    subtotal p z≤ subtotal p y ∧ subtotal p y≤ subtotal p z+(above p y).card*(z/p) := by
  have sub : above p z⊆above p y := fun h hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,le.trans_lt (mem_filter.mp hz).2⟩
  refine ⟨sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold magnitude;positivity),?_⟩
  have d : ∑ h∈above p y \ above p z,magnitude p h≤∑ _h∈above p y \ above p z,z/p := by
    apply sum_le_sum
    intro h hh
    obtain ⟨a,b⟩ := mem_sdiff.mp hh
    have h0 := (mem_filter.mp a).1
    have v : |(S' h p:ℝ)|≤z := le_of_not_gt fun e => b (mem_filter.mpr ⟨h0,e⟩)
    exact div_le_div_of_nonneg_right v (Nat.cast_nonneg _)
  have count : ((above p y \ above p z).card:ℝ)≤(above p y).card := by exact_mod_cast card_le_card sdiff_subset
  have step := mul_le_mul_of_nonneg_right count (div_nonneg pos (Nat.cast_nonneg p))
  simp only [sum_const,nsmul_eq_mul] at d
  have total := sum_sdiff sub (f:=magnitude p)
  unfold subtotal
  linarith only [total,d,step]

theorem original {ι : Type*} {l : Filter ι} {p : ι → ℕ}
    (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop) {t : ℝ} (ht : 0<t) :
    Tendsto (fun i => subtotal (p i) (t*√(p i:ℝ))/(log (p i:ℝ))^2) l (𝓝 (1/(4*π^2))) := by
  let s := t+5
  have hs : 4< s := by dsimp [s];linarith
  have cmp : t≤ s := by dsimp [s];linarith
  have base := ThetaHardySquareRootMass.original pr P hs
  have logs := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp P)
  have E := ((ThetaHardyAllHeightTails.original pr P ht).const_mul s).div_atTop logs
  have lim := base.add E
  rw [add_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' base lim
  · filter_upwards with i
    exact div_le_div_of_nonneg_right (range_size (p:=p i) (mul_le_mul_of_nonneg_right cmp (sqrt_nonneg (p i:ℝ)))
      (mul_nonneg (by linarith : 0≤ s) (sqrt_nonneg _))).1 (sq_nonneg _)
  · filter_upwards [P.eventually_gt_atTop 1] with i pi
    have q := (range_size (p:=p i) (mul_le_mul_of_nonneg_right cmp (sqrt_nonneg (p i:ℝ)))
      (mul_nonneg (by linarith : 0≤ s) (sqrt_nonneg _))).2
    have h := div_le_div_of_nonneg_right q (sq_nonneg (log (p i:ℝ)))
    rw [add_div] at h
    apply h.trans_eq
    congr 1
    have rp : 0<√(p i:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have lp := log_pos (show (1:ℝ)<p i by exact_mod_cast pi)
    change (above (p i) (t*√(p i:ℝ))).card*(s*√(p i:ℝ)/p i)/(log (p i:ℝ))^2 =
      s*((above (p i) (t*√(p i:ℝ))).card/(√(p i:ℝ)*log (p i:ℝ)))/log (p i:ℝ)
    have root := mul_self_sqrt (Nat.cast_nonneg (p i))
    field_simp [rp.ne',lp.ne',Nat.cast_ne_zero.mpr (show p i≠0 by omega)]
    linear_combination ((above (p i) (t*√(p i:ℝ))).card:ℝ)*root

theorem signed {t : ℝ} (ht : 0<t) (neg : Bool) :
    Tendsto (fun p : ℕ => part p (t*√(p:ℝ)) neg/(log p)^2) primes (𝓝 (1/(8*π^2))) := by
  let s := t+5
  have hs : 4< s := by dsimp [s];linarith
  have lower (neg : Bool) : ∀ p : ℕ,part p (s*√(p:ℝ)) neg≤part p (t*√(p:ℝ)) neg := by
    intro p
    have y := mul_le_mul_of_nonneg_right (show t≤ s by dsimp [s];linarith) (sqrt_nonneg (p:ℝ))
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by unfold magnitude;positivity)
    exact fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,y.trans_lt (mem_filter.mp hz).2⟩
  have up := (original odd top ht).sub (ThetaHardyPrimeBalancedMass.original hs (!neg))
  rw [show 1/(4*π^2)-1/(8*π^2)=1/(8*π^2) by ring] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (ThetaHardyPrimeBalancedMass.original hs neg) up
  · exact Eventually.of_forall fun p => div_le_div_of_nonneg_right (lower neg p) (sq_nonneg _)
  · filter_upwards with p
    have eq := both p (mul_nonneg ht.le (sqrt_nonneg (p:ℝ))) neg
    change _ ≤ subtotal p (t*√(p:ℝ))/(log p)^2-part p (s*√(p:ℝ)) (!neg)/(log p)^2
    rw [←eq,add_div]
    linarith only [div_le_div_of_nonneg_right (lower (!neg) p) (sq_nonneg (log (p:ℝ)))]

end Arxiv.«2501.03234».ThetaHardyAllHeightMass
#print axioms Arxiv.«2501.03234».ThetaHardyAllHeightMass.original
#print axioms Arxiv.«2501.03234».ThetaHardyAllHeightMass.signed
