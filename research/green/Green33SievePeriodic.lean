import Green33SieveSquareRoots
import Green33ReducedResidueCount

/-! Count the possible preceding square roots after sieving one fixed gap
by finitely many prime divisors of the modulus. -/
namespace Green33OrderSieve
open Finset

theorem period_pos (S:Finset ℕ) (ok:∀ p∈S,eligible p) : 0<period S := by
  exact prod_pos (fun p hp=>(ok p hp).1.pos)

theorem avoiding_shift (S:Finset ℕ) (ok:∀ p∈S,eligible p) (j:ℕ) (jl:1≤j) (ju:j≤10) :
    ∃ b:ℕ,∀ m:ℕ,(∀ p∈S,¬p∣m^2+j) → (period S).Coprime (m+b) := by
  classical
  let root (p:ℕ):ℕ:=if hp:p∈S then (square_root (ok p hp) jl ju).choose else 0
  have localRoot (p:ℕ) (hp:p∈S):p∣(root p)^2+j := by
    dsimp only [root];rw [dif_pos hp];exact (square_root (ok p hp) jl ju).choose_spec
  apply coprime_shift S (fun p hp=>(ok p hp).1) root
  intro m avoid p hp neg
  apply avoid p hp
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have base:((root p:ℕ):ZMod p)^2+j=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (localRoot p hp)
  push_cast
  rw [neg,neg_sq,base]

/-- In each complete block the translate of the reduced residues has size
φ(P); the same bound also applies to the last incomplete block. -/
theorem periodic_count (S:Finset ℕ) (ok:∀ p∈S,eligible p) (j K:ℕ) (jl:1≤j) (ju:j≤10) :
    ((range K).filter fun m=>∀ p∈S,¬p∣m^2+j).card≤(K/period S+1)*(period S).totient := by
  classical
  obtain ⟨b,shift⟩:=avoiding_shift S ok j jl ju
  exact shifted_count _ _ b (period_pos S ok) _ shift

#print axioms period_pos
#print axioms avoiding_shift
#print axioms periodic_count
end Green33OrderSieve
