import ArtinFourthRootCutoff
import ArtinTotalMeanError

/-! Prime-normalized errors in the progression 1 modulo d. -/

set_option pp.fullNames true

open Finset Filter Real
open scoped Topology
namespace ArtinPrimitiveRootsConjecture.TranslatedVariance

def Level : Prop := Tendsto
    (fun X : ℕ => (∑ d ∈ Icc 1 (cutoff X), error X d)/(X.primeCounting:ℝ)) atTop (𝓝 0)

theorem fixed_progression (lev : Level) {d : ℕ} (dp : 0 < d) :
    Tendsto (fun X : ℕ => (progression X d:ℝ)/X.primeCounting) atTop (𝓝 (1/(d.totient:ℝ))) := by
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lev
  filter_upwards [cutoff_tendsto.eventually (eventually_ge_atTop d),
    Nat.tendsto_primeCounting.eventually (eventually_ge_atTop 1)] with X hx hpi
  have pp : (0:ℝ)<X.primeCounting := by exact_mod_cast (show 0<X.primeCounting from hpi)
  have single := single_le_sum (f:=error X) (fun q _ => abs_nonneg _) (mem_Icc.mpr ⟨dp,hx⟩)
  have eq : (progression X d:ℝ)/X.primeCounting-1/(d.totient:ℝ) =
      ((progression X d:ℝ)-(X.primeCounting:ℝ)/d.totient)/X.primeCounting := by
    field_simp [pp.ne',show (d.totient:ℝ)≠0 by exact_mod_cast (Nat.totient_pos.mpr dp).ne']
  rw [Real.norm_eq_abs,eq,abs_div,abs_of_pos pp]
  exact div_le_div_of_nonneg_right single pp.le

theorem fixed_truncation (lev : Level) (K : ℕ) :
    Tendsto (fun X : ℕ => truncatedTotal K X/X.primeCounting) atTop
      (𝓝 (finiteProduct K.primesLE)) := by
  classical
  let Q := K.primesLE
  have prime : ∀ q ∈ Q, q.Prime := fun q => Nat.prime_of_mem_primesLE
  rw [finite_product_expansion Q prime]
  have term (T : Finset ℕ) (ht : T ∈ Q.powerset) :=
    (fixed_progression lev (prod_pos (fun q h => (prime q ((mem_powerset.mp ht) h)).pos))).const_mul
      (coefficient T)
  have sum := tendsto_finsetSum Q.powerset term
  convert sum using 1
  · ext X
    rw [truncatedTotal,total_truncation Q prime,Finset.sum_div]
    apply sum_congr rfl
    intro T _
    ring
  · congr 1
    apply sum_congr rfl
    intro T _
    ring

#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.fixed_progression
#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.fixed_truncation

end ArtinPrimitiveRootsConjecture.TranslatedVariance
