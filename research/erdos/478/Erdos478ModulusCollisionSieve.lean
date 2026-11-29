import Erdos478OrderedCollisionAccounting
import Mathlib.NumberTheory.Divisors

/-! # Counting moduli that identify equal observations on distinct indices -/
namespace Erdos478.ModularDecoding
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

def tagged (f : ℕ → V) (m n : ℕ) := (f n,n%m)

/-- The total number of increasing collision pairs over the selected moduli is an exact divisor sum. -/
theorem modular_pair_sum (I : Finset ℕ) (f : ℕ → V) (M : Finset ℕ) :
    ∑ m∈M,(repeats I (tagged f m)).card =
      ∑ e∈repeats I f,(M.filter fun m => m∣e.2-e.1).card := by
  have slice (m : ℕ) :
      repeats I (tagged f m)=(repeats I f).filter (fun e => m∣e.2-e.1) := by
    ext ⟨i,j⟩
    simp only [repeats,tagged,mem_filter,mem_product,Prod.mk.injEq]
    constructor
    · rintro ⟨hi,ij,eq,hm⟩
      exact ⟨⟨hi,ij,eq⟩,(Nat.modEq_iff_dvd' ij.le).mp hm⟩
    · rintro ⟨⟨hi,ij,eq⟩,hm⟩
      exact ⟨hi,ij,eq,(Nat.modEq_iff_dvd' ij.le).mpr hm⟩
  simp_rw [slice,card_filter]
  rw [sum_comm]

/-- A bound on the number of divisors of each actual gap controls total decoding failures. -/
theorem modular_loss_budget (I : Finset ℕ) (f : ℕ → V) (M : Finset ℕ) (D : ℕ)
    (cap : ∀ e∈repeats I f,(M.filter fun m => m∣e.2-e.1).card≤D) :
    (∑ m∈M,(I.card-(I.image (tagged f m)).card)) ≤ (repeats I f).card*D := by
  calc
    _ ≤ ∑ m∈M,(repeats I (tagged f m)).card := sum_le_sum fun _ _ => loss_le_repeats ..
    _ = _ := modular_pair_sum ..
    _ ≤ ∑ _e∈repeats I f,D := sum_le_sum cap
    _ = _ := by simp

#print axioms modular_pair_sum
#print axioms modular_loss_budget
end
end Erdos478.ModularDecoding
