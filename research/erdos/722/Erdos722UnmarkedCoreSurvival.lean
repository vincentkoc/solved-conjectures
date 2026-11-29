import Erdos722CoreTailBounds
import Erdos722UnmarkedRankProfile

/-! # Limiting survival function for the common dimension of an unmarked class -/
namespace Erdos722.UnmarkedClassLaw
open ConjugacyCensus ConjugacyMultiplicity Filter FourPoint QuadCompletion QuadSwitch
  LatinFillings MaximalMotions SlopeCensus SteinerConjugacy
open scoped Topology
noncomputable section
attribute [local instance] cubeOrder cubeDec

private theorem scaled_remaining {k : ℕ → ℕ} {x : ℝ}
    (hk : Tendsto (fun d : ℕ => (k d:ℝ)/d) atTop (𝓝 x)) :
    Tendsto (fun d : ℕ => ((d-k d:ℕ):ℝ)/d) atTop (𝓝 (max 0 (1-x))) := by
  apply Tendsto.congr' _ ((tendsto_const_nhds (x:=(0:ℝ))).max ((tendsto_const_nhds (x:=(1:ℝ))).sub hk))
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [scaled_sub,div_self (by exact_mod_cast (Nat.ne_of_gt hd))]

theorem tail_count_limit {k : ℕ → ℕ} {x : ℝ}
    (hk : Tendsto (fun d : ℕ => (k d:ℝ)/d) atTop (𝓝 x)) :
    Tendsto (fun d : ℕ => 1440*(Nat.card (CoreTail d (k d)):ℝ)/(d:ℝ)^5)
      atTop (𝓝 ((max 0 (1-x))^5)) := by
  have ht := scaled_remaining hk
  have dec (a : ℝ) := tendsto_const_div_atTop_nhds_zero_nat a
  have low := ((tendsto_const_nhds (x:=(0:ℝ))).max (ht.sub (dec 21))).pow 5
  have high := (ht.add (dec 51)).pow 5
  rw [sub_zero,max_eq_right (le_max_left _ _)] at low
  rw [add_zero] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards with d
    have h : (((d-k d-21:ℕ):ℝ))^5≤1440*(Nat.card (CoreTail d (k d)):ℝ) := by exact_mod_cast (core_tail_bounds d (k d)).1
    change (max 0 (((d-k d:ℕ):ℝ)/d-21/d))^5≤_
    rw [←show (((d-k d-21:ℕ):ℝ))/d=max 0 (((d-k d:ℕ):ℝ)/d-21/d) by exact scaled_sub _ 21 _,div_pow]
    exact div_le_div_of_nonneg_right h (by positivity)
  · filter_upwards with d
    have h : 1440*(Nat.card (CoreTail d (k d)):ℝ)≤(((d-k d:ℕ):ℝ)+51)^5 := by exact_mod_cast (core_tail_bounds d (k d)).2
    change _≤(((d-k d:ℕ):ℝ)/d+51/d)^5
    rw [←add_div,div_pow]
    exact div_le_div_of_nonneg_right h (by positivity)

abbrev ClassCoreTail {d : ℕ} (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (k : ℕ) :=
  {q : Quotient (groupConjugacy hd g u) // k≤((conjugacyClasses hd g u) q).1.core}

theorem actual_core_tail {d : ℕ} (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (k : ℕ) :
    Nat.card (ClassCoreTail hd g u k)=Nat.card (CoreTail d k) :=
  Nat.card_congr (Equiv.subtypeEquiv (conjugacyClasses hd g u) fun _ => Iff.rfl)

/-- Along every sequence of thresholds, including thresholds tending to or exceeding the ambient dimension. -/
theorem core_survival_limit (g : ∀ d,Gauge d) (u : ∀ d,BlockOffsets (cubeRule d))
    {k : ℕ → ℕ} {x : ℝ} (hk : Tendsto (fun d : ℕ => (k d:ℝ)/d) atTop (𝓝 x)) :
    Tendsto (fun d : ℕ => if hd : 3≤d then
      (Nat.card (ClassCoreTail hd (g d) (u d) (k d)):ℝ)/number hd (g d) (u d) else 0)
      atTop (𝓝 ((max 0 (1-x))^5)) := by
  have h := ((tail_count_limit hk).div class_limit (by norm_num)).div_const 1440
  convert h.congr' _ using 1
  · ring_nf
  · filter_upwards [eventually_ge_atTop 3] with d hd
    have nz : (d:ℝ)≠0 := by exact_mod_cast (show d≠0 by omega)
    rw [dif_pos hd,actual_core_tail,number,Nat.card_congr (conjugacyClasses hd (g d) (u d))]
    simp only [Pi.div_apply]
    field_simp

#print axioms tail_count_limit
#print axioms actual_core_tail
#print axioms core_survival_limit
end
end Erdos722.UnmarkedClassLaw
