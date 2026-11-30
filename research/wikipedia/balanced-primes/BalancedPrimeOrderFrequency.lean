import BalancedPrimeSizeBound
import BalancedPrimeIndexCutoff

/-! # Frequency bounds on the original balanced-prime indices of each order -/

open Finset Real Filter
open scoped Topology
namespace BalancedPrimes.WindowCount

theorem index_rate {k : ℕ} (hk : 0<k) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ N : ℕ in atTop,
      ((indices k N).card:ℝ)*(log N)^(1/(2*(k:ℝ))) ≤ D*N*(1+log (log N))^(2*k+1) := by
  obtain ⟨C,c1,cb⟩ := prime_index_budget k
  let K := countConstant k
  let m := 2*k+1
  let b : ℝ := 1/(2*(k:ℝ))
  have kp : 0<K := by dsimp [K,countConstant,spanPower]; positivity
  have bpos : 0<b := by dsimp [b]; positivity
  have cp : 0<C := zero_lt_one.trans_le c1
  refine ⟨K*C*5^m,by positivity,?_⟩
  filter_upwards [cb,(prime_cutoff_grows k).eventually (size_bound hk),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with N bu rel hL hn
  let X := primeAt (N+k)
  let L := log (X:ℝ)
  let U := log (N:ℝ)
  let B := 1+log U
  have nu : 1 ≤ U := hL
  have xN : N ≤ X := (Nat.le_add_right N k).trans (primeAt_strict.id_le _)
  have ul : U ≤ L := log_le_log (by exact_mod_cast (show 0<N by omega)) (by exact_mod_cast xN)
  have lp : 0<L := zero_lt_one.trans_le (nu.trans ul)
  have ub : 0<U := zero_lt_one.trans_le nu
  have b1 : 1 ≤ B := by dsimp only [B]; linarith only [log_nonneg nu]
  have big := rel N le_rfl
  change ((indices k N).card:ℝ)*L^spanPower k ≤ K*X*(1+log L)^m at big
  obtain ⟨xc,lg⟩ := bu
  change (X:ℝ) ≤ C*N*L at xc
  change L ≤ 4*U at lg
  have ulog := log_le_log lp lg
  rw [log_mul (by norm_num) ub.ne'] at ulog
  have lnb : 1+log L ≤ 5*B := by
    dsimp only [B]
    linarith only [ulog,log_nonneg nu,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have loss : (1+log L)^m ≤ 5^m*B^m :=
    (pow_le_pow_left₀ (by linarith only [log_nonneg (nu.trans ul)]) lnb m).trans_eq (mul_pow ..)
  have fact : L^spanPower k = L^b*L := by
    change L^(1+b)=L^b*L
    rw [rpow_add lp,rpow_one,mul_comm]
  rw [fact] at big
  have h := (mul_le_mul (mul_le_mul_of_nonneg_left xc kp.le) loss
    (pow_nonneg (by linarith only [log_nonneg (nu.trans ul)]) _) (by positivity))
  have step : ((indices k N).card:ℝ)*L^b ≤ K*C*5^m*N*B^m := by
    apply le_of_mul_le_mul_right (a:=L) _ lp
    calc
      _ = ((indices k N).card:ℝ)*(L^b*L) := mul_assoc ..
      _ ≤ _ := big.trans h
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left (rpow_le_rpow ub.le ul bpos.le) (Nat.cast_nonneg _)).trans step

theorem index_power {k : ℕ} (hk : 0<k) {δ : ℝ} (hd : δ<1/(2*(k:ℝ))) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ N : ℕ in atTop,
      ((indices k N).card:ℝ)*(log N)^δ ≤ D*N := by
  let b : ℝ := 1/(2*(k:ℝ))
  let m := 2*k+1
  obtain ⟨C,cp,h⟩ := index_rate hk
  have tr : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lr := tr.eventually (log_power_le (a:=(m:ℝ)) (sub_pos.mpr hd))
  refine ⟨C*2^m,by positivity,?_⟩
  filter_upwards [h,lr,(tendsto_log_atTop.comp tr).eventually_ge_atTop 1,tr.eventually_ge_atTop 1]
    with N main ll ul nu
  let U := log (N:ℝ)
  change 1 ≤ log U at ul
  change 1 ≤ U at nu
  have up : 0<U := zero_lt_one.trans_le nu
  change (log U)^((m:ℕ):ℝ) ≤ U^(b-δ) at ll
  rw [rpow_natCast] at ll
  have ext : (1+log U)^m ≤ 2^m*U^(b-δ) := by
    calc
      _ ≤ (2*log U)^m := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left ll (by positivity)
  change ((indices k N).card:ℝ)*U^b ≤ C*N*(1+log U)^m at main
  have bpow : U^δ*U^(b-δ)=U^b := by rw [← rpow_add up]; congr 1; ring
  apply le_of_mul_le_mul_right (a:=U^(b-δ)) _ (rpow_pos_of_pos up _)
  calc
    _ = ((indices k N).card:ℝ)*U^b := by rw [mul_assoc,bpow]
    _ ≤ _ := main.trans (mul_le_mul_of_nonneg_left ext (by positivity))
    _ = _ := by ring

theorem index_density {k : ℕ} (hk : 0<k) :
    Tendsto (fun N : ℕ => ((indices k N).card:ℝ)/N) atTop (𝓝 0) := by
  let δ : ℝ := (1/(2*(k:ℝ)))/2
  have pos : 0<(1/(2*(k:ℝ))) := by positivity
  have dp : 0<δ := half_pos pos
  obtain ⟨C,cp,h⟩ := index_power hk (half_lt_self pos)
  have tr : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tend := tendsto_const_nhds (x:=C) |>.mul ((tendsto_rpow_neg_atTop dp).comp tr)
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ (by simpa using tend)
  filter_upwards [h,tr.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with N hn hl n1
  change ((indices k N).card:ℝ)/N ≤ C*(log N)^(-δ)
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lp : 0<log (N:ℝ) := zero_lt_one.trans_le hl
  rw [rpow_neg lp.le,← div_eq_mul_inv,div_le_div_iff₀ np (rpow_pos_of_pos lp _)]
  exact hn

end BalancedPrimes.WindowCount

#print axioms BalancedPrimes.WindowCount.index_rate
#print axioms BalancedPrimes.WindowCount.index_power
#print axioms BalancedPrimes.WindowCount.index_density
