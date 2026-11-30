import Green51SparseRowRank
import Green51ManyCircuitReadings

/-! # Polynomially many forbidden directions above half the rank -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51HigherCircuitCovers
open scoped Classical BigOperators
namespace Green51SparseDirections

variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G] [Fintype G]

theorem rank_obstruction (D : Finset G) (g k h r : ℕ) (hg : 0 < g) (hk : 0 < k)
    (girth : ∀ R ⊆ D,Odd R.card → (∑ a ∈ R,a) = 0 → g ≤ R.card)
    (no : ¬∃ f : G →ₗ[F] (Fin k → F),∀ x ∈ D,f x ≠ 0)
    (space : (h + 1) * (Module.finrank F G + 1 + r) ≤ (2 * h + 1) * g) :
    r.choose k ≤ D.card * h.choose k := by
  classical
  obtain ⟨C,Z,gl,dim,S,A,sc,az,cover,ct⟩ := obstruction_rows D g k hg hk girth no
  obtain ⟨w,budget,count⟩ := residual_tradeoff C Z S A k h sc az cover ct
  have big := (space.trans (Nat.mul_le_mul_left (2 * h + 1) gl)).trans budget
  have end' := Nat.mul_le_mul_left (h + 1) (Nat.add_le_add_right dim w)
  rw [Nat.add_comm Z.card C.card] at end'
  have compare := Nat.le_of_mul_le_mul_left (big.trans end') (by omega)
  have rw' : r ≤ w := by omega
  simpa using (Nat.choose_le_choose k rw').trans count

theorem power_obstruction (D : Finset G) (g k h r : ℕ) (hg : 0 < g) (hk : 0 < k)
    (girth : ∀ R ⊆ D,Odd R.card → (∑ a ∈ R,a) = 0 → g ≤ R.card)
    (no : ¬∃ f : G →ₗ[F] (Fin k → F),∀ x ∈ D,f x ≠ 0)
    (space : (h + 1) * (Module.finrank F G + 1 + r) ≤ (2 * h + 1) * g) :
    (r + 1 - k) ^ k ≤ D.card * h ^ k := by
  have count := rank_obstruction D g k h r hg hk girth no space
  calc (r + 1 - k) ^ k ≤ r.descFactorial k := r.pow_sub_le_descFactorial k
       _ = k.factorial * r.choose k := Nat.descFactorial_eq_factorial_mul_choose _ _
       _ ≤ k.factorial * (D.card * h.choose k) := Nat.mul_le_mul_left _ count
       _ = D.card * h.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose];ring
       _ ≤ _ := Nat.mul_le_mul_left _ (h.descFactorial_le_pow k)

end Green51SparseDirections

#print axioms Green51SparseDirections.rank_obstruction
#print axioms Green51SparseDirections.power_obstruction
