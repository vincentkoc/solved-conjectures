import Green39FixedCosetCoverage
import Green39TripleEntropy

/-! # Uniform failure probability for a prescribed periodic template at critical density -/

open Real Filter Topology Finset Green39FixedCosetCoverage Green39IndependentSliceProbability Green39TripleEntropy
open scoped Classical Pointwise

namespace Green39CriticalCosetRates

theorem upper_rate {a b : ℝ} (one : 1<a) (ab : a<b) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G], (Fintype.card G).sqrt=k →
      ∀ H : AddSubgroup G,k≤Nat.card H → ∃ T : Finset G,H≤Green39FullCoverPeriods.periods T ∧
        T.card<⌈b*k*log k⌉₊+Nat.card H ∧ chance (fun A => A+T≠univ) k ≤ 4*exp (-(a-1)*log k) := by
  have ap := zero_lt_one.trans one
  have bp := ap.trans ab
  have gap := sub_pos.mpr ab
  have top : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually (polynomial_domination (C:=4*b) zero_lt_one (by positivity) 1),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (3*a/(b-a)),
    top.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2:ℕ)] with k lar big zz two
  intro G _ _ eq H large
  let N := Fintype.card G
  let L := ⌈b*k*log k⌉₊
  have kk : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have ko : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
  have nz : (0:ℝ)<N := by exact_mod_cast Fintype.card_pos (α:=G)
  have fit : k ≤ N := eq ▸ Nat.sqrt_le_self _
  have sq : (k:ℝ)^2≤N := by exact_mod_cast (show k^2≤N by rw [←eq];exact Nat.sqrt_le' _)
  have sq' : (N:ℝ) ≤ ((k:ℝ)+1)^2 := by exact_mod_cast (show N≤(k+1)^2 by simpa [←eq,N] using (Nat.lt_succ_sqrt' N).le)
  have lo : b*(k:ℝ)*log k ≤ L := Nat.le_ceil _
  have mult : 4*b*log k ≤ (k:ℝ) := by simpa only [pow_one,one_mul,exp_log kk] using lar
  have len : L≤N := by
    apply Nat.ceil_le.mpr
    nlinarith only [mul_le_mul_of_nonneg_right mult kk.le,sq,sq_nonneg (k:ℝ)]
  obtain ⟨T,_,sz,per,prob⟩ := rounded H len fit
  refine ⟨T,per,sz,prob.trans ?_⟩
  have quotient : (N:ℝ)/k ≤ 4*k := by
    apply (div_le_iff₀ kk).mpr
    nlinarith only [sq',ko,mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) ko, mul_nonneg (sub_nonneg.mpr ko) kk.le]
  have diff := (div_le_iff₀ gap).mp big
  have rate : a*N ≤ b*(k:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left sq' ap.le,mul_le_mul_of_nonneg_left diff kk.le, mul_le_mul_of_nonneg_left ko ap.le]
  have exponent : a*log k ≤ ((L:ℝ)*k)/N := by
    apply (le_div_iff₀ nz).mpr
    nlinarith only [mul_le_mul_of_nonneg_right rate (zero_le_one.trans zz),mul_le_mul_of_nonneg_right lo kk.le]
  have dims : N=Nat.card H*Fintype.card (G ⧸ H) := by
    simpa [N,Nat.card_eq_fintype_card,Nat.mul_comm] using H.card_eq_card_quotient_mul_card_addSubgroup
  have index : (Fintype.card (G ⧸ H):ℝ) ≤ N/k := by
    apply (le_div_iff₀ kk).mpr
    exact_mod_cast (by rw [dims,Nat.mul_comm];exact Nat.mul_le_mul_right _ large : Fintype.card (G ⧸ H)*k ≤ N)
  calc
    _ ≤ (4*(k:ℝ))*exp (-a*log k) := mul_le_mul (index.trans quotient) (exp_le_exp.mpr (by rw [neg_div];linarith only [exponent])) (exp_nonneg _) (by positivity)
    _ = _ := by
      have h : (k:ℝ)*exp (-a*log k)=exp (-(a-1)*log k) := by
        rw [←exp_log kk,←exp_add,exp_log kk]
        congr 1
        ring
      rw [mul_assoc,h]

#print axioms upper_rate

end Green39CriticalCosetRates
