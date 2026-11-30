import Green51SquareRootSizeWitness
import Green51IteratedBudgetRate

/-! # Logarithmic affine flats at square-root cardinality -/

open scoped Pointwise

open Finset Filter Green53BasisHoles
namespace Green51BirthdayFlatBound
open scoped Classical Topology

theorem original {ε : ℝ} (hε : 0<ε) : ∀ᶠ n : ℕ in atTop,
    (Green51.guaranteedMaxCosetDim n (1/Real.sqrt ((2:ℝ)^n)):ℝ) ≤ (4+ε)*(Nat.log 2 n:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,overhead_eventually hε] with n hn cap
  have small : (Green51.guaranteedMaxCosetDim n (1/Real.sqrt ((2:ℝ)^n)):ℝ)≤(overhead n:ℝ)+1 := by
    exact_mod_cast critical_dimension (by omega : 0<n)
  exact small.trans cap

theorem witnesses {ε : ℝ} (hε : 0<ε) : ∀ᶠ n : ℕ in atTop, ∃ A : Finset (Cube n),
    A.card=2^((n+1)/2) ∧ (maxCosetDim (ZMod 2) (Cube n) (↑(A+A):Set _):ℝ)≤(4+ε)*(Nat.log 2 n:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,overhead_eventually hε] with n hn cap
  obtain ⟨A,card,small⟩ := half_cardinality (by omega : 0<n)
  exact ⟨A,card,(show (maxCosetDim (ZMod 2) (Cube n) (↑(A+A):Set _):ℝ)≤(overhead n:ℝ)+1 by exact_mod_cast small).trans cap⟩

theorem uniform_budgets {ε : ℝ} (hε : 0<ε) : ∀ᶠ n : ℕ in atTop, ∀ m≤2^n,
    ∃ A : Finset (Cube n),A.card=m ∧ (maxCosetDim (ZMod 2) (Cube n) (↑(A+A):Set _):ℝ)≤
      ((2*Nat.clog 2 m-n:ℕ):ℝ)+(4+ε)*(Nat.log 2 n:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,overhead_eventually hε] with n hn cap
  intro m hm
  obtain ⟨A,card,small⟩ := exact_size (by omega : 0<n) hm
  have real : (maxCosetDim (ZMod 2) (Cube n) (↑(A+A):Set _):ℝ)≤((2*Nat.clog 2 m-n:ℕ):ℝ)+(overhead n:ℝ) := by exact_mod_cast small
  exact ⟨A,card,real.trans (by linarith)⟩

end Green51BirthdayFlatBound

#print axioms Green51BirthdayFlatBound.original
#print axioms Green51BirthdayFlatBound.witnesses
#print axioms Green51BirthdayFlatBound.uniform_budgets
