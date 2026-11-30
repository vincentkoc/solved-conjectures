import SierpinskiPrimeExceptions
import SierpinskiGreedyOriginal

/-! # Prime frequencies of ordered completions at the least possible first denominator -/

namespace SierpinskiEgyptianFractionConjecture.FixedFirst
open Finset Real Filter CunninghamChain.PrivateFactors
open scoped Topology Classical
noncomputable section

def below (X : ℕ) (c : ℝ) := X.primesLE.filter fun p ↦
  ((tails p (first p)).ncard:ℝ) < (log p)^c

private theorem cutoff (c : ℝ) (cl : c < log 3) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop,
      6*(log X)^c ≤ (3:ℝ)^((1-ε)*loglogN X) := by
  have lp : 0 < log 3 := log_pos (by norm_num)
  let ε := (log 3-c)/(2*log 3)
  have ep : 0 < ε := div_pos (sub_pos.mpr cl) (by positivity)
  have delta : (1-ε)*log 3-c=(log 3-c)/2 := by dsimp [ε];field_simp;ring
  have pos : 0 < (1-ε)*log 3-c := by rw [delta];linarith
  refine ⟨ε,ep,?_⟩
  filter_upwards [loglog_top.eventually_ge_atTop (log 6/((1-ε)*log 3-c)),eventually_ge_atTop 2] with X hx big
  have lxp : 0 < log X := log_pos (by exact_mod_cast (show 1<X by omega))
  rw [Real.rpow_def_of_pos lxp,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3)]
  conv_lhs => lhs;rw [←exp_log (by norm_num : (0:ℝ)<6)]
  rw [← exp_add,exp_le_exp]
  have := (div_le_iff₀ pos).mp hx
  dsimp [loglogN] at *
  linarith

/-- For every exponent below log 3, at most 3+C π(X)/log log X primes up to X
have fewer than (log p)^c completions of their smallest permitted first denominator. -/
theorem below_bound (bv : CunninghamChain.PrimeSeedSieve.BombieriVinogradov) (c : ℝ)
    (cn : 0 ≤ c) (cl : c < log 3) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((below X c).card:ℝ) ≤ 3+C*X.primeCounting/loglogN X := by
  obtain ⟨ε,ep,compare⟩ := cutoff c cl
  obtain ⟨C,cp,bound⟩ := prime_exception_bound bv ep
  refine ⟨C,cp,?_⟩
  filter_upwards [compare,bound,loglog_top.eventually_ge_atTop 1] with X cut count ll
  have sub : below X c ⊆ (5:ℕ).primesLE ∪ scarce X ((1-ε)*loglogN X) := by
    intro p hp
    obtain ⟨mem,lt⟩ := mem_filter.mp hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp mem
    by_cases small : p ≤ 5
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨small,pr⟩)
    · have mono : (log p)^c ≤ (log X)^c := Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast pr.one_le))
        (Real.log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast le)) cn
      exact mem_union_right _ (mem_filter.mpr ⟨mem,by omega,
        (mul_lt_mul_of_pos_left (lt.trans_le mono) (by norm_num : (0:ℝ)<6)).trans_le cut⟩)
  have finite := (card_le_card sub).trans (card_union_le ..)
  rw [show (5:ℕ).primesLE.card=3 by decide] at finite
  exact (by exact_mod_cast finite : ((below X c).card:ℝ) ≤ 3+(scarce X ((1-ε)*loglogN X)).card).trans
    (add_le_add_right ((le_div_iff₀ (by linarith : 0 < loglogN X)).mpr count) _)

theorem below_density (bv : CunninghamChain.PrimeSeedSieve.BombieriVinogradov) (c : ℝ)
    (cn : 0 ≤ c) (cl : c < log 3) :
    Tendsto (fun X : ℕ ↦ ((below X c).card:ℝ)/X.primeCounting) atTop (𝓝 0) := by
  obtain ⟨C,_,bound⟩ := below_bound bv c cn cl
  have piTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  have lim := (piTop.const_div_atTop (3:ℝ)).add (loglog_top.const_div_atTop C)
  rw [zero_add] at lim
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) _ lim
  filter_upwards [bound,piTop.eventually_ge_atTop 1] with X b one
  have pos : 0 < (X.primeCounting:ℝ) := by change 1 ≤ (X.primeCounting:ℝ) at one;linarith
  calc
    _ ≤ (3+C*X.primeCounting/loglogN X)/X.primeCounting := div_le_div_of_nonneg_right b pos.le
    _ = 3/(X.primeCounting:ℝ)+C/loglogN X := by field_simp

end
end SierpinskiEgyptianFractionConjecture.FixedFirst

#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.below_bound
#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.below_density
