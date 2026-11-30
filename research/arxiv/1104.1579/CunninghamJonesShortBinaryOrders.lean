import Mathlib.NumberTheory.Chebyshev
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorization.Basic

/-! A finite weighted count of odd primes for which two has small multiplicative order. -/
namespace CunninghamChain.JonesFactorCounting
open Finset
open scoped Classical
noncomputable section

def mersenneProduct (D : ℕ) := ∏ i ∈ range D, (2^(i+1)-1 : ℕ)

theorem mersenne_product_pos (D : ℕ) : 0<mersenneProduct D := by
  apply prod_pos
  intro i _
  have h := Nat.one_lt_pow (by omega : i+1≠0) (by decide : 1<2)
  omega

theorem mersenne_product_le (D : ℕ) : mersenneProduct D≤2^(D^2) := by
  calc mersenneProduct D ≤ ∏ _i∈range D, 2^D := by
         apply prod_le_prod'
         intro i hi
         exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (mem_range.mp hi))
       _ = 2^(D^2) := by simp [←pow_mul,sq]

theorem binary_order_return {q : ℕ} (hp : q.Prime) (odd : Odd q) :
    0<orderOf (2:ZMod q) ∧ q∣2^orderOf (2:ZMod q)-1 := by
  have eq (k : ℕ) : orderOf (2:ZMod q)∣k ↔ 2^k ≡ 1 [MOD q] := by
    rw [orderOf_dvd_iff_pow_eq_one,←ZMod.natCast_eq_natCast_iff]
    simp
  have d := (eq q.totient).2 (Nat.ModEq.pow_totient odd.coprime_two_left)
  exact ⟨Nat.pos_of_dvd_of_pos d (Nat.totient_pos.mpr hp.pos),((eq _).1 (dvd_refl _)).symm.dvd'⟩

theorem weighted_short_orders (S : Finset ℕ) (n D : ℕ)
    (small : ∀ q∈S, q.Prime ∧ Odd q ∧ 2^n≤q ∧ orderOf (2:ZMod q)≤D) :
    n*S.card≤D^2 := by
  have sub : S⊆(mersenneProduct D).primeFactors := by
    intro q h
    obtain ⟨p,o,_,cap⟩ := small q h
    obtain ⟨pos,div⟩ := binary_order_return p o
    apply Nat.mem_primeFactors.mpr
    refine ⟨p,div.trans ?_,(mersenne_product_pos D).ne'⟩
    let i := orderOf (2:ZMod q)-1
    have eq : i+1=orderOf (2:ZMod q) := by dsimp [i];omega
    have mem : i∈range D := mem_range.mpr (by omega)
    simpa only [eq,mersenneProduct] using dvd_prod_of_mem (fun k : ℕ => 2^(k+1)-1) mem
  have divides := (prod_dvd_prod_of_subset S _ id sub).trans (Nat.prod_primeFactors_dvd _)
  have cap := Nat.le_of_dvd (mersenne_product_pos D) divides
  have lower : (2^n)^S.card ≤ ∏ q∈S, q := by
    simpa using (prod_le_prod' (s:=S) (f:=fun _ => 2^n) (g:=id) fun q h => (small q h).2.2.1)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [pow_mul]
  exact lower.trans (cap.trans (mersenne_product_le D))

#print axioms weighted_short_orders
end
end CunninghamChain.JonesFactorCounting
