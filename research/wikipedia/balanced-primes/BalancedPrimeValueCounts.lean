import BalancedPrimeOrderFrequency

/-! # Counting prime values whose index satisfies the balanced equation -/

open Finset Real Filter
namespace BalancedPrimes.WindowCount

def balancedValue (k p : ℕ) : Prop :=
  ∃ n : ℕ, primeAt n=p ∧ k≤n ∧
    2*k*primeAt n = ∑ i ∈ Ioc 0 k, (primeAt (n-i)+primeAt (n+i))

open scoped Classical in
noncomputable def primeValues (k X : ℕ) := (range X).filter (balancedValue k)

theorem values_cutoff (k X : ℕ) :
    (primeValues k X).card ≤ (indices k (Nat.count Nat.Prime X-(k+1))).card + (k+1) := by
  classical
  let N := Nat.count Nat.Prime X
  let M := N-(k+1)
  have bound := card_le_card_of_injOn (s:=primeValues k X) (t:=indices k N) (Nat.count Nat.Prime) (by
    intro p hp
    obtain ⟨hp,n,eq,kn,bal⟩ := mem_filter.mp hp
    have e : Nat.count Nat.Prime p = n := by
      rw [← eq,primeAt_eq,Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    rw [e]
    refine mem_filter.mpr ⟨mem_range.mpr ?_,kn,bal⟩
    apply (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2
    simpa only [← primeAt_eq,eq] using (mem_range.mp hp : p<X))
    (by
      intro p hp q hq h
      obtain ⟨_,i,ip,_⟩ := mem_filter.mp hp
      obtain ⟨_,j,jq,_⟩ := mem_filter.mp hq
      rw [←ip,←jq,primeAt_eq,primeAt_eq,Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime,
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at h
      exact ip.symm.trans ((congrArg primeAt h).trans jq))
  have sub : indices k N ⊆ indices k M ∪ Ico M N := by
    intro n hn
    obtain ⟨hN,h⟩ := mem_filter.mp hn
    by_cases lo : n<M
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr lo,h⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨Nat.le_of_not_lt lo,mem_range.mp hN⟩)
  have sz := bound.trans ((card_le_card sub).trans (card_union_le _ _))
  have sm : (Ico M N).card ≤ k+1 := by simp only [Nat.card_Ico]; dsimp [M]; omega
  exact sz.trans (Nat.add_le_add_left sm _)

theorem value_rate {k : ℕ} (hk : 0<k) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      ((primeValues k X).card:ℝ)*(log X)^spanPower k ≤ C*X*(1+log (log X))^(2*k+1) := by
  let K := countConstant k
  have kp : 0<K := by dsimp [K,countConstant,spanPower]; positivity
  refine ⟨K+(k+1),by positivity,?_⟩
  have logSmall := tendsto_natCast_atTop_atTop.eventually
    (log_power_le (a:=spanPower k) (by norm_num : (0:ℝ)<1))
  filter_upwards [size_bound hk,eventually_ge_atTop (primeAt k+1),logSmall,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with X big count hsmall log1
  let M := Nat.count Nat.Prime X-(k+1)
  have many : k<Nat.count Nat.Prime X := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2 (by
    rw [← primeAt_eq]; omega)
  have cut : primeAt (M+k)<X := by
    rw [primeAt_eq,← Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime]
    change Nat.count Nat.Prime X-(k+1)+k < Nat.count Nat.Prime X
    omega
  have b := big M cut.le
  have c : ((primeValues k X).card:ℝ) ≤ (indices k M).card+(k+1:ℝ) := by exact_mod_cast values_cutoff k X
  have logb : (log (X:ℝ))^spanPower k ≤ (X:ℝ) := by simpa only [Function.comp_apply,rpow_one] using hsmall
  have lpos : 0 ≤ log (X:ℝ) := zero_le_one.trans log1
  have sc := mul_le_mul_of_nonneg_right c (rpow_nonneg lpos (spanPower k))
  have lg1 : 1 ≤ 1+log (log (X:ℝ)) := le_add_of_nonneg_right (log_nonneg log1)
  have mult := mul_le_mul_of_nonneg_left (one_le_pow₀ lg1 (n:=2*k+1))
    (by positivity : 0 ≤ (k+1:ℝ)*(X:ℝ))
  have e := mul_le_mul_of_nonneg_left logb (by positivity : 0 ≤ (k+1:ℝ))
  change ((indices k M).card:ℝ)*_ ≤ K*X*_ at b
  linarith only [b,sc,e,mult]

theorem value_power {k : ℕ} (hk : 0<k) {s : ℝ} (hs : s<spanPower k) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ((primeValues k X).card:ℝ)*(log X)^s ≤ C*X := by
  let a := spanPower k
  let m := 2*k+1
  obtain ⟨C,cp,rate⟩ := value_rate hk
  have tr : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C*2^m,by positivity,?_⟩
  filter_upwards [rate,tr.eventually (log_power_le (a:=(m:ℝ)) (sub_pos.mpr hs)),
    tr.eventually_ge_atTop 1,(tendsto_log_atTop.comp tr).eventually_ge_atTop 1] with X h tail t1 ll
  let U := log (X:ℝ)
  change 1 ≤ U at t1
  change 1 ≤ log U at ll
  change (log U)^(m:ℝ) ≤ U^(a-s) at tail
  rw [rpow_natCast] at tail
  have ext : (1+log U)^m ≤ 2^m*U^(a-s) := by
    calc
      _ ≤ (2*log U)^m := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left tail (by positivity)
  have up : 0<U := zero_lt_one.trans_le t1
  apply le_of_mul_le_mul_right (a:=U^(a-s)) _ (rpow_pos_of_pos up _)
  calc
    _ = ((primeValues k X).card:ℝ)*U^a := by rw [mul_assoc,← rpow_add up]; congr 2; ring
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left ext (by positivity))
    _ = _ := by ring

end BalancedPrimes.WindowCount

#print axioms BalancedPrimes.WindowCount.values_cutoff
#print axioms BalancedPrimes.WindowCount.value_rate
#print axioms BalancedPrimes.WindowCount.value_power
