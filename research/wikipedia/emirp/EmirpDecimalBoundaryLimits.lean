import EmirpCumulativePrimeRatios

/-! Subsequential ordinary prime frequencies at each whole leading-digit boundary. -/
namespace Emirp.Orientation
open Finset Filter Real
open scoped Topology

theorem prime_count_all (x : ℕ) : count (fun _ => True) x=x.primeCounting' := by
  classical
  simp [count,← Nat.primesBelow_card_eq_primeCounting',Nat.primesBelow]

private theorem ordinary_all_scaled (ap : ProgressionCounts) :
    asymptotic (fun _ => True) 1 := by
  have h := ap 1 0 (by decide) (by decide) (by decide)
  simpa only [asymptotic,count,Nat.mod_one,reduceCtorEq,true_and,and_true,Nat.totient_one,
    Nat.cast_one,div_one] using h

private theorem total_prefix (ap : ProgressionCounts) {j : ℕ} (small : j≤9) :
    Tendsto (fun k : ℕ => (∑ i∈range j,(row smaller (i+1) k:ℝ))*weight k)
      atTop (𝓝 (∑ i∈range j,digitRate (i+1))) := by
  have pieces (i : ℕ) (hi : i∈range j) := digit_block_limit ap (b:=i+1) (by omega)
    (by have := mem_range.mp hi; omega)
  simpa only [sum_mul] using tendsto_finsetSum (range j) pieces

theorem decade_end (ap : ProgressionCounts) :
    Tendsto (fun k : ℕ => (count smaller (10^k):ℝ)/(10^k:ℕ).primeCounting')
      atTop (𝓝 (1/2:ℝ)) := by
  have grow : Tendsto (fun k : ℕ => 10^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(10:ℕ))
  have g := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (Nat.tendsto_primeCounting'.comp grow)
  apply ratio_from_increments (w:=weight) (B:=9) (by norm_num) g (fun k => by unfold weight; positivity)
  · have h := total_prefix ap (j:=9) (by decide)
    have exactSum : ∑ i∈range 9, digitRate (i+1)=(1/2:ℝ)*9 := by norm_num [sum_range_succ,digitRate,endings,pairRate]
    rw [exactSum] at h
    apply h.congr'
    filter_upwards with k
    have eq := congrArg (fun n : ℕ => (n:ℝ)) (count_through_rows smaller 9 k)
    simp only [Nat.cast_add,Nat.cast_sum] at eq
    rw [pow_succ' 10 k,show (9+1:ℕ)=10 from rfl] at *
    congr 1
    linarith
  · have h := (scaled_block (ordinary_all_scaled ap) (a:=1) (b:=10) (by decide) (by decide)).comp grow
    norm_num only [Nat.cast_one,Nat.cast_ofNat,show (10:ℝ)-1=9 by norm_num,mul_one] at h
    apply h.congr'
    filter_upwards with k
    have eq := congrArg (fun n : ℕ => (n:ℝ)) (count_block (fun _ => True) (A:=10^k) (B:=10*10^k)
      (Nat.le_mul_of_pos_left _ (by decide)))
    simp only [prime_count_all,Nat.cast_add] at eq
    simp only [Function.comp_apply,one_mul,weight,pow_succ' 10 k,mul_div_assoc]
    rw [eq]
    ring

noncomputable def boundaryRate (j : ℕ) := ((1/2:ℝ)+∑ i∈range j,digitRate (i+1))/(j+1:ℕ)

theorem boundary_fraction (ap : ProgressionCounts) {j : ℕ} (small : j≤9) :
    Tendsto (fun k : ℕ => (count smaller ((j+1)*10^k):ℝ)/((j+1)*10^k).primeCounting')
      atTop (𝓝 (boundaryRate j)) := by
  have grow : Tendsto (fun k : ℕ => 10^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(10:ℕ))
  have den (a : ℕ) (pos : 0<a) : Tendsto (fun k : ℕ => (((a*10^k).primeCounting':ℕ):ℝ)*weight k)
      atTop (𝓝 (a:ℝ)) := by
    simpa only [Function.comp_def,prime_count_all,mul_one,weight,mul_div_assoc] using
      (stretched_count (ordinary_all_scaled ap) a pos).comp grow
  have baseline := (decade_end ap).mul (den 1 (by decide))
  simp only [one_mul,Nat.cast_one,mul_one] at baseline
  have start : Tendsto (fun k : ℕ => (count smaller (10^k):ℝ)*weight k) atTop (𝓝 (1/2:ℝ)) := by
    apply baseline.congr'
    filter_upwards [(Nat.tendsto_primeCounting'.comp grow).eventually_gt_atTop 0] with k pos
    have nz : (((10^k:ℕ).primeCounting'):ℝ)≠0 := by exact_mod_cast pos.ne'
    change (_/_)*(_*weight k)=_
    field_simp
  have res := (start.add (total_prefix ap small)).div (den (j+1) (by omega)) (by positivity)
  apply res.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k gt
  have big : 1<(10^k:ℕ) := Nat.one_lt_pow gt.ne' (by decide)
  have nz : weight k≠0 := (div_pos (log_pos (by exact_mod_cast big)) (by positivity)).ne'
  have eq := congrArg (fun n : ℕ => (n:ℝ)) (count_through_rows smaller j k)
  simp only [Nat.cast_add,Nat.cast_sum] at eq
  change (_*weight k+_*weight k)/(_*weight k)=_
  rw [← add_mul,← eq]
  exact mul_div_mul_right _ _ nz

theorem two_boundary_values : boundaryRate 0=1/2 ∧ boundaryRate 1=5/16 ∧ boundaryRate 2=7/24 := by
  norm_num [boundaryRate,sum_range_succ,digitRate,endings,pairRate]

#print axioms Emirp.Orientation.decade_end
#print axioms Emirp.Orientation.boundary_fraction
#print axioms Emirp.Orientation.two_boundary_values

end Emirp.Orientation
