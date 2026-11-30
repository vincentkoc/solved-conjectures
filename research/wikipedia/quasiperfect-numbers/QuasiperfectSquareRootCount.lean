import FormalConjectures.Wikipedia.QuasiperfectNumbers
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! # Counting the square roots of unity at odd moduli -/

namespace QuasiperfectNumbers.DivisorSpacing

private abbrev Involutions (m : ℕ) := {z : ZMod m // z*z = 1}

private theorem count_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    Nat.card (Involutions (a*b)) ≤ Nat.card (Involutions a) * Nat.card (Involutions b) := by
  let _ : NeZero a := ⟨ha.ne'⟩
  let _ : NeZero b := ⟨hb.ne'⟩
  let E := ZMod.chineseRemainder h
  let pair (z : Involutions (a*b)) : Involutions a × Involutions b :=
    (⟨(E z.1).1, congrArg Prod.fst (by simpa using congrArg E z.2 : E z.1 * E z.1 = 1)⟩,
     ⟨(E z.1).2, congrArg Prod.snd (by simpa using congrArg E z.2 : E z.1 * E z.1 = 1)⟩)
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective pair
  intro v w H
  apply Subtype.ext
  apply E.injective
  exact Prod.ext (congrArg (fun z : Involutions a × Involutions b ↦ z.1.val) H)
    (congrArg (fun z : Involutions a × Involutions b ↦ z.2.val) H)

private theorem prime_power_count {p k : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    Nat.card (Involutions (p^k)) ≤ 2 := by
  classical
  let R := ZMod (p^k)
  let _ : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : IsCyclic Rˣ := ZMod.isCyclic_units_of_prime_pow p hp h2 k
  let s := Finset.univ.filter (fun u : Rˣ ↦ u^2=1)
  have hcard : s.card ≤ 2 := IsCyclic.card_pow_eq_one_le (by decide : 0 < 2)
  let lift (z : Involutions (p^k)) : s := by
    let u : Rˣ := ⟨z.1,z.1,z.2,z.2⟩
    refine ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    apply Units.ext
    change z.1 ^ 2 = 1
    simpa [pow_two] using z.2
  have hinj : Function.Injective lift := by
    intro v w h
    exact Subtype.ext (congrArg (fun z : s ↦ (z.1 : R)) h)
  simpa using (Nat.card_le_card_of_injective lift hinj).trans (by simpa using hcard : Nat.card s ≤ 2)

theorem square_roots_one_count (m : ℕ) (hm : Odd m) :
    Nat.card {z : ZMod m // z*z = 1} ≤ m.divisors.card := by
  change Nat.card (Involutions m) ≤ _
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hm
  | one =>
    calc
      _ ≤ 1 := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
      _ = _ := by simp
  | prime_pow p k hp hk =>
    have h2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_odd_iff_even.mpr (even_two.pow_of_ne_zero hk.ne')) hm
    have hcard : (p^k).divisors.card = k+1 := by
      rw [← ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply_prime_pow hp]
    rw [hcard]
    exact (prime_power_count hp h2).trans (by omega)
  | coprime a b ha hb hc ia ib =>
    rw [Nat.odd_mul] at hm
    rw [← ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
      ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply]
    exact (count_coprime (by omega) (by omega) hc).trans (Nat.mul_le_mul (ia hm.1) (ib hm.2))

end QuasiperfectNumbers.DivisorSpacing

#print axioms QuasiperfectNumbers.DivisorSpacing.square_roots_one_count
