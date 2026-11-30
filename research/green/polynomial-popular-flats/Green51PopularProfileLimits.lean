import Green51AllThresholdRankBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Uniform convergence of the normalized threshold profile -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green51SparseFlatMatchings Green51TypicalGraphDoubles Green51PopularGraphDimensions
namespace Green51PolynomialPopularFlats
open scoped Classical Pointwise
local notation "F" => ZMod 2

theorem profile_failure_limit (n x : ℕ→ℕ) (E : ∀ m, Cube (n m) ≃ₗ[F] Cube (x m)×Cube m)
    (dim : ∀ m, n m=x m+m) (shapes : ∀ m, m≤x m ∧ x m≤ m+1) :
    Tendsto (fun m => fraction (all_failures (E m))) atTop (𝓝 0) := by
  have half : Tendsto (fun m : ℕ => m/2) atTop atTop := tendsto_atTop.2 fun l => by
    filter_upwards [eventually_ge_atTop (2*l)] with m hm;omega
  have h : Tendsto (fun m : ℕ => (m:ℝ)/2^m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : 1<(2:ℝ)))
  have upper : Tendsto (fun m : ℕ => 100*((m/2:ℕ):ℝ)/2^(m/2)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (h.comp half).const_mul 100
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun m => fraction_nonneg _
  filter_upwards [eventually_ge_atTop (2^40)] with m big
  obtain ⟨left,right⟩ := shapes m
  have nm := dim m
  have raw := uniform_tail (E m) nm (by omega) left right
  apply raw.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have nat : Nat.log 2 (n m)+1≤10*(m/2) := by have a := Nat.log_le_self 2 (n m);omega
  have real : (Nat.log 2 (n m):ℝ)+1≤10*((m/2:ℕ):ℝ) := by exact_mod_cast nat
  linarith

theorem error_ratio : Tendsto (fun n : ℕ => (profile_error n:ℝ)/(Nat.log 2 n:ℝ)) atTop (𝓝 0) := by
  have prior := Green51BirthdayFlatBound.secondary_ratio.const_mul 2
  simp only [mul_zero] at prior
  apply squeeze_zero (fun n => by positivity) _ prior
  intro n
  rw [←mul_div_assoc];apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [profile_error,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (Nat.log 2 n+1))]

theorem truncation_identity {n h : ℕ} (hl : 0<Nat.log 2 n) :
    (profile_value n h:ℝ)/(Nat.log 2 n:ℝ)=max 0 (1-(Nat.log 2 h:ℝ)/(Nat.log 2 n:ℝ)) := by
  let L := Nat.log 2 n
  let j := Nat.log 2 h
  have p : (0:ℝ)<L := by exact_mod_cast hl
  change ((L-j:ℕ):ℝ)/(L:ℝ)=max 0 (1-(j:ℝ)/(L:ℝ))
  by_cases fit : j≤L
  · have real : (j:ℝ)≤L := by exact_mod_cast fit
    have rat := (div_le_one p).mpr real
    rw [max_eq_right (by linarith only [rat]),Nat.cast_sub fit,sub_div,div_self p.ne']
  · have real : (L:ℝ)≤j := by exact_mod_cast (by omega : L≤j)
    have rat := (one_le_div p).mpr real
    rw [max_eq_left (by linarith only [rat]),Nat.sub_eq_zero_of_le (by omega)];simp

noncomputable def normalized_failures {n x m : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (ε : ℝ) :
    Finset (Cube x→Cube m) := univ.filter fun f => ∃ h, 0<h ∧ ε≤
      |(popular_rank E.toAddEquiv f h:ℝ)/(Nat.log 2 n:ℝ)-max 0 (1-(Nat.log 2 h:ℝ)/(Nat.log 2 n:ℝ))|

theorem normalized_profile (n x : ℕ→ℕ) (E : ∀ m, Cube (n m) ≃ₗ[F] Cube (x m)×Cube m)
    (dim : ∀ m, n m=x m+m) (shapes : ∀ m, m≤x m ∧ x m≤ m+1) {ε : ℝ} (he : 0<ε) :
    Tendsto (fun m => fraction (normalized_failures (E m) ε)) atTop (𝓝 0) := by
  classical
  have hn : Tendsto n atTop atTop := tendsto_atTop.2 fun l => by
    filter_upwards [eventually_ge_atTop l] with m hm;rw [dim];omega
  have small := (error_ratio.comp hn).eventually_lt_const he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (profile_failure_limit n x E dim shapes)
  · exact Eventually.of_forall fun m => fraction_nonneg _
  filter_upwards [small,(Green51BirthdayFlatBound.log_grows.comp hn).eventually_ge_atTop 1] with m cost pos
  apply fraction_mono
  intro f hf
  obtain ⟨h,hp,away⟩ := (mem_filter.mp hf).2
  refine mem_filter.mpr ⟨mem_univ _,h,hp,?_⟩
  by_contra! ok
  let r := popular_rank (E m).toAddEquiv f h
  let v := profile_value (n m) h
  let e := profile_error (n m)
  let L := Nat.log 2 (n m)
  have lop : (0:ℝ)<L := by exact_mod_cast pos
  rw [←truncation_identity pos] at away
  change ε≤|(r:ℝ)/(L:ℝ)-(v:ℝ)/(L:ℝ)| at away
  have a : (v:ℝ)≤e+(r:ℝ) := by exact_mod_cast ok.1
  have b : (r:ℝ)≤v+(e:ℝ) := by exact_mod_cast ok.2
  change (e:ℝ)/(L:ℝ)<ε at cost
  rw [←sub_div,abs_div,abs_of_pos lop] at away
  have small' := (div_lt_iff₀ lop).mp cost
  have large' := (le_div_iff₀ lop).mp away
  have abs : |(r:ℝ)-v|≤e := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

end Green51PolynomialPopularFlats

#print axioms Green51PolynomialPopularFlats.profile_failure_limit
#print axioms Green51PolynomialPopularFlats.error_ratio
#print axioms Green51PolynomialPopularFlats.truncation_identity
#print axioms Green51PolynomialPopularFlats.normalized_failures
#print axioms Green51PolynomialPopularFlats.normalized_profile
