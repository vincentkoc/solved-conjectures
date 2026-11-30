import Green51MultiplicityBudgets
import Green51RectangularFlatTails

/-! # Probability and rank estimates for slowly growing thresholds -/

open scoped Pointwise

open Filter Topology Green51SparseFlatMatchings Green51RectangularGraphFlats
namespace Green51PopularGraphDimensions
open scoped Classical

theorem half_decay {b m : ℕ} (fit : 2*b≤ m) :
    (8*(2:ℝ)^b+1)/(2:ℝ)^m≤9/2^(m/2) := by
  have h := pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) (show b+m/2≤ m by omega)
  rw [pow_add] at h
  have one : (1:ℝ)≤2^b := one_le_pow₀ (by norm_num)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [h,mul_le_mul_of_nonneg_right one (show 0≤(2:ℝ)^(m/2) by positivity)]

theorem cost_ratio (n j : ℕ→ℕ) (hn : Tendsto n atTop atTop)
    (slow : Tendsto (fun i => (j i:ℝ)/(Nat.log 2 (n i):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => (multiplicity_cost (j i):ℝ)/(Nat.log 2 (n i):ℝ)) atTop (𝓝 0) := by
  let L := fun i => Nat.log 2 (n i)
  have hl : Tendsto L atTop atTop := Green51BirthdayFlatBound.log_grows.comp hn
  have inv : Tendsto (fun i => (1:ℝ)/(L i:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat.comp hl
  have bound : Tendsto (fun i => 2*((j i:ℝ)/(L i:ℝ))+4*(1/(L i:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (slow.const_mul 2).add (inv.const_mul 4)
  apply squeeze_zero (fun i => by positivity) _ bound
  intro i
  change (multiplicity_cost (j i):ℝ)/(L i:ℝ)≤_
  have hi : (multiplicity_cost (j i):ℝ)≤2*(j i:ℝ)+4 := by exact_mod_cast cost_linear (j i)
  calc
    _ ≤ (2*(j i:ℝ)+4)/(L i:ℝ) := div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)
    _ = _ := by ring

theorem rank_accuracy {n r j : ℕ} {ε : ℝ} (he : 0<ε) (hl : 0<Nat.log 2 n)
    (lo : Nat.log 2 n-multiplicity_cost j≤r) (up : r≤block_dim n)
    (lc : (multiplicity_cost j:ℝ)/(Nat.log 2 n:ℝ)<ε)
    (uc : (4*(Nat.log 2 (Nat.log 2 n+1):ℝ)+36)/(Nat.log 2 n:ℝ)<ε) :
    |(r:ℝ)/(Nat.log 2 n:ℝ)-1|<ε := by
  let L := Nat.log 2 n
  have p : (0:ℝ)<L := by exact_mod_cast hl
  have h₁ : L≤r+multiplicity_cost j := by dsimp [L];omega
  have h₂ : r≤L+Nat.log 2 (L+1)+14 := by simpa [L,block_dim,cut_dim,Nat.add_assoc] using up
  have rl : (L:ℝ)≤r+(multiplicity_cost j:ℝ) := by exact_mod_cast h₁
  have ru : (r:ℝ)≤L+(Nat.log 2 (L+1):ℝ)+14 := by exact_mod_cast h₂
  change (multiplicity_cost j:ℝ)/(L:ℝ)<ε at lc
  change (4*(Nat.log 2 (L+1):ℝ)+36)/(L:ℝ)<ε at uc
  have h := (div_lt_iff₀ p).mp lc
  have h' := (div_lt_iff₀ p).mp uc
  change |(r:ℝ)/(L:ℝ)-1|<ε
  rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ p,div_lt_iff₀ p]
  constructor <;> nlinarith only [rl,ru,h,h',Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (L+1))]

end Green51PopularGraphDimensions

#print axioms Green51PopularGraphDimensions.half_decay
#print axioms Green51PopularGraphDimensions.cost_ratio
#print axioms Green51PopularGraphDimensions.rank_accuracy
