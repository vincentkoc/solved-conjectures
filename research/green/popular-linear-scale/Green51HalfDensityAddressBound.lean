import Green51TransportedAddresses

/-! # Half-density examples giving a linear obstruction at every dimension -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green53ParityThreshold Module
open scoped Classical
namespace Green51AddressPopularity

theorem parameters (n : ℕ) (hn : 2 ≤ n) : ∃ s t : ℕ, n=2^s+s+t ∧ n<4*2^s := by
  let s := Nat.log 2 (n/2)
  have lo : 2^s ≤ n/2 := Nat.pow_log_le_self 2 (by omega)
  have up : n/2 < 2^s*2 := by
    simpa [s,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1<2) (n/2)
  have small : s ≤ 2^s := Nat.lt_two_pow_self.le
  exact ⟨s,n-(2^s+s),by omega,by omega⟩

theorem every_dimension (n : ℕ) (hn : 2 ≤ n) : ∃ A : Finset (Cube n),
    2*A.card = 2^n ∧ ∀ (H : Submodule F (Cube n)) (b : ℕ), n ≤ finrank F H+b →
      ∃ z ∈ H, n*(representatives A z).card ≤ 2*b*2^n := by
  obtain ⟨s,t,size,large⟩ := parameters n hn
  refine ⟨input s t size,input_card s t size,?_⟩
  intro H b high
  obtain ⟨z,hz,small⟩ := witness s t size H high
  refine ⟨z,hz,?_⟩
  calc _ ≤ (4*2^s)*(representatives (input s t size) z).card :=
             Nat.mul_le_mul_right _ large.le
       _ = 2*(2*2^s*(representatives (input s t size) z).card) := by ring
       _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 small

end Green51AddressPopularity

#print axioms Green51AddressPopularity.parameters
#print axioms Green51AddressPopularity.every_dimension
