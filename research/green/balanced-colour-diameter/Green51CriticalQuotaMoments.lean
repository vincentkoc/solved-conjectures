import Green51OmissionMomentCounts
import Green51OmissionMomentScales

/-! # Every binomial moment of the total number of missing colour and direction pairs -/

open scoped Pointwise

open Filter Real Finset Green51PartitionFailure
open scoped Topology Classical
namespace Green51BalancedOmissions

theorem sampling_room (N K : ℕ → ℕ) (s : ℕ)
    (grow : Tendsto (fun n => (N n:ℝ)) atTop atTop)
    (small : Tendsto (fun n => (K n:ℝ)/(N n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,2*(3*s+1)*(K n+1) ≤ N n := by
  have inv := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop grow
  have z := (small.add inv).const_mul (2*(3*(s:ℝ)+1))
  norm_num only [zero_add,mul_zero] at z
  filter_upwards [grow.eventually_gt_atTop 0,z.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n pos h
  change 2*(3*(s:ℝ)+1)*((K n:ℝ)/N n+1/N n)<1 at h
  rw [←add_div,←mul_div_assoc,div_lt_one pos] at h
  exact_mod_cast h.le

theorem quota_moment_limit {V : ℕ → Type*} [∀ n,AddCommGroup (V n)]
    [∀ n,Module (ZMod 2) (V n)] [∀ n,DecidableEq (V n)] [∀ n,Fintype (V n)]
    (L K : ℕ → ℕ) (f : ∀ n,V n → Fin (L n)) {lam : ℝ}
    (grow : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop)
    (sites : Tendsto (fun n => (L n)*(Fintype.card (V n)-1)) atTop atTop)
    (kp : ∀ᶠ n in atTop,1 ≤ K n)
    (size : ∀ᶠ n in atTop,∀ i,K n ≤ (word_cell (f n) i).card ∧ (word_cell (f n) i).card ≤ K n+1)
    (small : Tendsto (fun n => (K n:ℝ)/Fintype.card (V n)) atTop (𝓝 0))
    (tiny : Tendsto (fun n => ((K n:ℝ)+1)^3/(Fintype.card (V n):ℝ)^2) atTop (𝓝 0))
    (mass : Tendsto (fun n => ((L n*(Fintype.card (V n)-1):ℕ):ℝ)*
      exp (-((K n:ℝ)^2/(2*Fintype.card (V n))))) atTop (𝓝 lam)) (r : ℕ) :
    Tendsto (fun n => quota_moment (f n) r) atTop (𝓝 (lam^r/(r.factorial:ℝ))) := by
  let N := fun n => Fintype.card (V n)
  let M := fun n => L n*(N n-1)
  let a := fun n => (K n:ℝ)^2/(2*N n)
  let E := fun n => (r:ℝ)*balanced_error (N n) (K n) r
  have ez : Tendsto E atTop (𝓝 0) := by
    simpa only [mul_zero] using (balanced_error_limit (fun n => (N n:ℝ)) (fun n => (K n:ℝ)) r grow small tiny).const_mul (r:ℝ)
  have neg : Tendsto (fun n => -E n) atTop (𝓝 0) := by simpa using ez.neg
  have low := coefficient_limit M a (fun n => -E n) r sites mass neg
  have high := coefficient_limit M a E r sites mass ez
  have band := sampling_room N K r grow small
  have bound : ∀ᶠ n in atTop,
      ((M n).choose r:ℝ)*exp (-(r:ℝ)*a n+-E n) ≤ quota_moment (f n) r ∧
      quota_moment (f n) r ≤ ((M n).choose r:ℝ)*exp (-(r:ℝ)*a n+E n) := by
    filter_upwards [kp,size,band] with n hn hs hr
    have result := finite_moment_bounds (f n) (K n) r hn hs hr
    simpa only [pair_space_card,sub_eq_add_neg] using result
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low high (bound.mono fun _ h => h.1) (bound.mono fun _ h => h.2)

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.sampling_room
#print axioms Green51BalancedOmissions.quota_moment_limit
