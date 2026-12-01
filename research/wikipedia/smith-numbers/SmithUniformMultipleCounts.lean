import SmithUniformSeedBudget

/-! A uniform count of Smith multiples through each sufficiently large cutoff. -/

set_option pp.fullNames true

namespace SmithNumber.MultipleCounts

open Real Filter Finset

noncomputable def threshold (c : ℝ) (X : ℕ) : ℝ :=
  let L := log (log X)
  exp (exp (c*(L/log L)))

theorem uniform_lower (B : DigitInput) {c : ℝ} (hc : 0 < c) (hc2 : c < log 2) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ threshold c X →
      threshold c X ≤ ((smithMultiples d X).card : ℝ) := by
  have lp : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨b,cb,bt⟩ := exists_between ((div_lt_one lp).mpr hc2)
  have bp : 0 < b := (div_pos hc lp).trans cb
  have e := seed_budget hc ((div_lt_iff₀ lp).mp cb)
  have lim : Tendsto (fun X : ℕ => log (log (X:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [lim.eventually e,lim.eventually (product_budget bp bt),
      lim.eventually_ge_atTop 64,eventually_ge_atTop 2] with X room cutoff big hx
  let L := log (log (X:ℝ))
  let M := ⌊16*L⌋₊
  let r := ⌊b*(L/log L)⌋₊
  obtain ⟨K,fits,count⟩ := room
  have lpos : 0 < L := by change 64 ≤ L at big;linarith
  have ll : 0 < log L := log_pos (by change 64 ≤ L at big;linarith)
  have small : r ≤ Nat.primeCounting M := by
    have ir : (r:ℝ) ≤ b*(L/log L) := Nat.floor_le (by positivity)
    have ub := prime_supply (L:=L) big
    exact_mod_cast ir.trans ((mul_le_of_le_one_left (by positivity) bt.le).trans ub)
  obtain ⟨P,prime,card,prod⟩ := small_prime_product small
  have size : 10^(4*(∏ p ∈ P,p)) ≤ X := by
    have hxR : 1 < (X:ℝ) := by exact_mod_cast (show 1<X by omega)
    have lg : 0 < log (X:ℝ) := log_pos hxR
    change 4*log 10 * (M:ℝ)^r ≤ exp L at cutoff
    rw [show exp L = log (X:ℝ) from exp_log lg] at cutoff
    have pr : ((∏ p ∈ P,p : ℕ):ℝ) ≤ (M:ℝ)^r := by exact_mod_cast prod
    have bound : ((4*(∏ p ∈ P,p) : ℕ):ℝ)*log 10 ≤ log (X:ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      nlinarith [mul_le_mul_of_nonneg_left pr (show 0 ≤ 4*log 10 by positivity)]
    have t := exp_le_exp.mpr bound
    rw [exp_nat_mul, exp_log (by norm_num),exp_log (by positivity)] at t
    exact_mod_cast t
  intro d hd hds
  have ds : d ≤ 2^K := by exact_mod_cast hds.trans count
  have finite := prime_product_count B prime hd ds (by simpa [card] using fits)
  have inc : smithMultiples d (10^(4*(∏ p ∈ P,p))) ⊆ smithMultiples d X := by
    intro z hz
    obtain ⟨h,pred⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans size⟩,pred⟩
  apply count.trans
  exact_mod_cast finite.trans (card_le_card inc)

#print axioms SmithNumber.MultipleCounts.threshold
#print axioms SmithNumber.MultipleCounts.uniform_lower

end SmithNumber.MultipleCounts
