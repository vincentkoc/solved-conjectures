import Green51LocalDimensionCounts
import Green51HyperplaneCylinderLift

/-! # Explicit long runs of small logarithmic corrections -/

open scoped Pointwise

open Finset Green51CircuitQuantization
namespace Green51CorrectionDistribution

theorem address_run {d : ℕ} (hd : 5≤ d) (j : ℕ) :
    reduction (2^d+d+j)≤ (d:ℝ)+j := by
  have p : 32≤ 2^d := Nat.pow_le_pow_right (n:=2) (by decide) hd
  induction j with
  | zero => simpa using (first_family hd).2
  | succ j ih =>
    have step := one_step (n:=2^d+d+j) (by omega)
    rw [←Nat.add_assoc]
    push_cast
    linarith only [ih,step]

theorem lower_run {d T : ℕ} (hd : 16≤ d) (lo : d+1≤ T) (hi : T≤ 2*d) :
    Ico (2^d+d) (2^d+T)⊆lowDimensions d ((T:ℝ)-1) := by
  have cap := exponential_reserve hd
  intro n hn
  obtain ⟨l,u⟩ := mem_Ico.mp hn
  let j := n-(2^d+d)
  have eq : n=2^d+d+j := by dsimp [j];omega
  have b := address_run (show 5≤ d by omega) j
  rw [←eq] at b
  have time : d+j+1≤ T := by omega
  have real : (d:ℝ)+j+1≤ T := by exact_mod_cast time
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by linarith only [b,real]⟩

end Green51CorrectionDistribution

#print axioms Green51CorrectionDistribution.address_run
#print axioms Green51CorrectionDistribution.lower_run
