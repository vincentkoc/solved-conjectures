import Green51AddressDimensionRuns
import Green51TypicalHyperplaneCorrection

/-! # Low corrections have natural density zero and arbitrarily long complete intervals -/

open scoped Pointwise

open Finset Filter Green51CircuitQuantization
open scoped Classical Topology
namespace Green51CorrectionDistribution

noncomputable def smallDimensions (a : ℝ) (X : ℕ) := (range X).filter fun (n : ℕ) => secondary n≤ a

theorem low_density {a : ℝ} (ha : a< 2) :
    Tendsto (fun X : ℕ => ((smallDimensions a X).card:ℝ)/X) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ (natural_density (2-a) (by linarith))
  apply Filter.Eventually.of_forall
  intro X
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  exact_mod_cast (card_le_card (show smallDimensions a X⊆exceptional_dimensions (2-a) X from by
    intro n h
    obtain ⟨hn,lo⟩ := mem_filter.mp h
    apply mem_filter.mpr
    refine ⟨hn,?_⟩
    rw [abs_of_nonpos (by linarith only [lo,ha])]
    linarith only [lo]))

theorem long_runs {a : ℝ} (ha : 1< a) (N L : ℕ) :
    ∃ X≥N, ∀ j< L, secondary (X+j)≤ a := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((L:ℝ)/(a-1))
  let d := max 16 (max k (max N L))
  have hd : 16≤ d := le_max_left _ _
  have hk' : k≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have NL : max N L≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have m := exponential_reserve hd
  have dr : (0:ℝ)< d := by exact_mod_cast (show 0< d by omega)
  have kd : (k:ℝ)≤ d := by exact_mod_cast hk'
  have size := (div_lt_iff₀ (by linarith only [ha] : 0< a-1)).1 (hk.trans_le kd)
  refine ⟨2^d+d,by omega,?_⟩
  intro j hj
  have pj : (j:ℝ)< L := by exact_mod_cast hj
  have logn : Nat.log 2 (2^d+d+j)=d := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ];omega)
  rw [secondary,logn]
  apply (div_le_iff₀ dr).2
  have u := address_run (show 5≤ d by omega) j
  linarith only [u,pj,size]

theorem sparse_and_thick {a : ℝ} (low : 1< a) (high : a< 2) :
    Tendsto (fun X : ℕ => ((smallDimensions a X).card:ℝ)/X) atTop (𝓝 0) ∧
      ∀ N L : ℕ, ∃ X≥N, ∀ j< L, secondary (X+j)≤ a :=
  ⟨low_density high,long_runs low⟩

end Green51CorrectionDistribution

#print axioms Green51CorrectionDistribution.smallDimensions
#print axioms Green51CorrectionDistribution.low_density
#print axioms Green51CorrectionDistribution.long_runs
#print axioms Green51CorrectionDistribution.sparse_and_thick
