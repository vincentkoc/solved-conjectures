import HosoyaColumnScarcity
import HosoyaRowWitnessPrimes

/-! Each marked residue forces a different large prime divisor in the actual triangle entry. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Finset
open scoped Classical Function
noncomputable section

abbrev modulus (S : Finset ℕ) := ∏ i : S,(i:ℕ)

theorem pairwise_indices {S : Finset ℕ} (prime : ∀ q∈S,q.Prime) :
    Pairwise (Nat.Coprime.onFun (fun i : S => (i:ℕ))) := by
  intro i j ne
  exact (Nat.coprime_primes (prime i i.2) (prime j j.2)).mpr (fun h => ne (Subtype.ext h))

def bigFactors (B n : ℕ) := n.primeFactors.filter (B<·)

theorem cast_marked {q : ℕ} (k : ℕ) : marked (k:ZMod q) ↔ q∣k ∨ q∣k+1 := by
  unfold marked
  rw [←add_eq_zero_iff_eq_neg,←Nat.cast_one (R:=ZMod q),←Nat.cast_add,
    ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff]

theorem forced_count (S : Finset ℕ) (prime : ∀ q∈S,q.Prime) {B a b : ℕ}
    (big : ∀ q∈S,5≤q ∧ B<witness q) (row : modulus S∣a+b+3) (positive : 0<a+b) :
    hitCount (ZMod.prodEquivPi (fun i : S => (i:ℕ)) (pairwise_indices prime)
      ((a+1:ℕ):ZMod (modulus S)))≤(bigFactors B (cell a b)).card := by
  have nz : cell a b≠0 := by
    rw [cell_formula]
    exact (Nat.add_pos_left (Nat.fib_pos.mpr positive) _).ne'
  apply Finset.card_le_card_of_injOn (fun i : S => witness i)
  · intro i hi
    have markedI := (Finset.mem_filter.mp hi).2
    rw [ZMod.prodEquivPi_apply,map_natCast] at markedI
    have dv : (i:ℕ)∣modulus S := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hit : (i:ℕ)∣a+1 ∨ (i:ℕ)∣a+2 := (cast_marked _).mp markedI
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨witness_prime (big i i.2).1,
      witness_cell (dv.trans row) hit,nz⟩,(big i i.2).2⟩
  · intro i _ j _ eq
    exact Subtype.ext (witness_injective (prime i i.2) (prime j j.2) (big i i.2).1 eq)

#print axioms cast_marked
#print axioms forced_count
end
end Arxiv.«2211.10788».DeterminantRows
