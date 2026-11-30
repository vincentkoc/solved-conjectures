import Erdos722AbelianInvolutionCounts
import Erdos722InvolutionMeanApproximation
import Erdos722WilsonPairSpectrum

/-! The same orders support six-point pair designs, cyclic groups, and mixed abelian groups. -/
namespace Erdos722.RegularPoisson
open Finset Filter Topology
open scoped Classical
noncomputable section

def sixOrder (m : ℕ) := 16^(m+1)
instance sixOrderNeZero (m : ℕ) : NeZero (sixOrder m) := ⟨by unfold sixOrder;positivity⟩

theorem sixOrder_grows : Tendsto sixOrder atTop atTop := by
  exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(16:ℕ))).comp (tendsto_add_atTop_nat 1)

theorem sixOrder_dimension (m : ℕ) : sixOrder m=2^(4*(m+1)) := by rw [pow_mul];rfl

theorem sixOrder_residue (m : ℕ) : sixOrder m%30=16 := by
  induction m with
  | zero => decide
  | succ m ih =>
    change (16^(m+1+1))%30=16
    rw [pow_succ,Nat.mul_mod,show 16^(m+1)%30=16 from ih]

theorem sixOrder_designs : ∀ᶠ m : ℕ in atTop,∃ D : Finset (Finset (Fin (sixOrder m))),D.IsBlockDesign 2 6 := by
  filter_upwards [sixOrder_grows.eventually (PairDesign.eventually_pair_design 6 (by decide))] with m des
  apply des
  have res := sixOrder_residue m
  have h5 : 5∣sixOrder m-1 := by omega
  have h15 : 15∣sixOrder m-1 := by omega
  have ev : 2∣sixOrder m := by omega
  intro i hi
  interval_cases i
  · change 15 ∣ (sixOrder m).choose 2
    obtain ⟨x,hx⟩ := ev
    obtain ⟨y,hy⟩ := h15
    rw [Nat.choose_two_right,hy,hx]
    refine ⟨x*y,?_⟩
    rw [show 2*x*(15*y)=15*(x*y)*2 by ring,Nat.mul_div_cancel _ (by decide : 0<2)]
  · simpa using h5

theorem cyclic_density (m : ℕ) : involutionDensity (CyclicPart (sixOrder m))=1/(sixOrder m:ℝ) := by
  have ev : 2∣sixOrder m := by have h := sixOrder_residue m;omega
  have cnt := squareUnits_count (CyclicPart (sixOrder m))
  rw [cyclic_squares _ ev] at cnt
  have one : (involutions (CyclicPart (sixOrder m))).card=1 := by omega
  simp [involutionDensity,one]

theorem mixed_density (a n : ℕ) : involutionDensity (MixedPart a n) =
    2/(2:ℝ)^(a+1)-1/Fintype.card (MixedPart a n) := by
  have cnt := squareUnits_count (MixedPart a n)
  rw [mixed_squares] at cnt
  have cc : ((involutions (MixedPart a n)).card:ℝ)+1=2*(2:ℝ)^n := by exact_mod_cast cnt.symm
  dsimp only [involutionDensity]
  rw [mixed_card, Nat.cast_pow,Nat.cast_ofNat,pow_add (2:ℝ) (a+1) n]
  rw [show ((involutions (MixedPart a n)).card:ℝ)=2*(2:ℝ)^n-1 by linarith only [cc]]
  field_simp

#print axioms sixOrderNeZero
#print axioms sixOrder_grows
#print axioms sixOrder_dimension
#print axioms sixOrder_residue
#print axioms sixOrder_designs
#print axioms cyclic_density
#print axioms mixed_density
end
end Erdos722.RegularPoisson
