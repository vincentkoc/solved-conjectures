import Green51SimultaneousPopularFlats
import Green51PopularThresholdLimits

/-! # Affine dimension of popular sums in a uniform binary graph -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green51SparseFlatMatchings Green51TypicalGraphDoubles Green51RectangularGraphFlats
namespace Green51PopularGraphDimensions
open scoped Classical Pointwise
local notation "F" => ZMod 2

noncomputable def rank_departure {n x m : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (H : ℕ) (ε : ℝ) :
    Finset (Cube x→Cube m) := univ.filter fun f => ∃ h, 1≤h ∧ h≤H ∧
      ε≤|(popular_rank E.toAddEquiv f h:ℝ)/(Nat.log 2 n:ℝ)-1|

theorem popular_graphs (n x j : ℕ→ℕ) (E : ∀ m, Cube (n m) ≃ₗ[F] Cube (x m)×Cube m)
    (dim : ∀ m, n m=x m+m) (shapes : ∀ m, m≤x m ∧ x m≤ m+1)
    (slow : Tendsto (fun m => (j m:ℝ)/(Nat.log 2 (n m):ℝ)) atTop (𝓝 0)) {ε : ℝ} (he : 0<ε) :
    Tendsto (fun m => fraction (rank_departure (E m) (2*2^(j m)) ε)) atTop (𝓝 0) := by
  classical
  have hn : Tendsto n atTop atTop := tendsto_atTop.2 fun l => by
    filter_upwards [eventually_ge_atTop l] with m hm
    rw [dim];omega
  have half : Tendsto (fun m : ℕ => m/2) atTop atTop := tendsto_atTop.2 fun l => by
    filter_upwards [eventually_ge_atTop (2*l)] with m hm;omega
  have small : Tendsto (fun m : ℕ => ((2:ℝ)^(m/2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1<(2:ℝ))).comp half)
  have squeeze : Tendsto (fun m : ℕ => (9:ℝ)/2^(m/2)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using small.const_mul 9
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds squeeze
  · exact Eventually.of_forall fun m => fraction_nonneg _
  filter_upwards [hn.eventually_ge_atTop (2^40),degree_room n j hn slow,
    (Green51BirthdayFlatBound.log_grows.comp hn).eventually_ge_atTop 1,
    (cost_ratio n j hn slow).eventually_lt_const he,
    (Green51BirthdayFlatBound.secondary_ratio.comp hn).eventually_lt_const he] with m large fit hl lc uc
  obtain ⟨left,right⟩ := shapes m
  have shape := dim m
  obtain ⟨budget,jm⟩ := budget_room (show 0<n m by omega) (show n m≤2*m+1 by omega) fit
  have sub : rank_departure (E m) (2*2^(j m)) ε⊆exceptional (E m) (j m) := by
    intro f hf
    obtain ⟨h,hp,hh,fl⟩ := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _,h,hp,hh,?_⟩
    by_contra! good
    exact (not_lt_of_ge fl) (rank_accuracy he hl good.1 good.2 lc uc)
  exact (fraction_mono sub).trans ((simultaneous_tail (E m) shape large left right (jm.trans_le left)).trans (half_decay budget))

theorem subpower_thresholds (n x H : ℕ→ℕ) (E : ∀ m, Cube (n m) ≃ₗ[F] Cube (x m)×Cube m)
    (dim : ∀ m, n m=x m+m) (shapes : ∀ m, m≤x m ∧ x m≤ m+1)
    (slow : Tendsto (fun m => (Nat.log 2 (H m):ℝ)/(Nat.log 2 (n m):ℝ)) atTop (𝓝 0)) {ε : ℝ} (he : 0<ε) :
    Tendsto (fun m => fraction (rank_departure (E m) (H m) ε)) atTop (𝓝 0) := by
  apply squeeze_zero (fun m => fraction_nonneg _) _ (popular_graphs n x (fun m => Nat.log 2 (H m)) E dim shapes slow he)
  intro m
  apply fraction_mono
  intro f hf
  obtain ⟨h,hp,hh,bad⟩ := (mem_filter.mp hf).2
  have hm : H m≤2*2^(Nat.log 2 (H m)) := by
    simpa only [pow_succ,Nat.mul_comm] using (Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) (H m)).le
  exact mem_filter.mpr ⟨mem_univ _,h,hp,hh.trans hm,bad⟩

end Green51PopularGraphDimensions

#print axioms Green51PopularGraphDimensions.rank_departure
#print axioms Green51PopularGraphDimensions.popular_graphs
#print axioms Green51PopularGraphDimensions.subpower_thresholds
