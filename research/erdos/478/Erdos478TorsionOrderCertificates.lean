import Erdos478PairedBinomialRoots

/-! Complete splitting of X^k-1 supplies the exact divisibility k ∣ p-1
when the characteristic does not divide k. -/
namespace Erdos478.PeriodWitness
open Polynomial Finset
open scoped Polynomial
theorem period_dvd {k p : ℕ} [Fact p.Prime] (hk : 0 < k) (cop : ¬p∣k)
    (split : (X^k-C 1 : (ZMod p)[X]).Splits) : k∣p-1 := by
  classical
  let : NeZero k := ⟨hk.ne'⟩
  let F : (ZMod p)[X] := X^k-C 1
  have nz : (k:ZMod p)≠0 := fun h ↦ cop ((ZMod.natCast_eq_zero_iff ..).mp h)
  have sep : F.Separable := separable_X_pow_sub_C 1 nz one_ne_zero
  let S : Finset (ZMod p) := ⟨F.roots,nodup_roots sep⟩
  have sc : S.card=k := split.natDegree_eq_card_roots.symm.trans natDegree_X_pow_sub_C
  have equiv : rootsOfUnity k (ZMod p) ≃ ↥S := rootsOfUnityEquivNthRoots (ZMod p) k
  have order : Nat.card (rootsOfUnity k (ZMod p))=k := (Nat.card_congr equiv).trans (by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe];exact sc)
  have div := (rootsOfUnity k (ZMod p)).card_subgroup_dvd_card
  rw [order,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime)] at div
  exact div

theorem period_from_short {k p : ℕ} [Fact p.Prime] (hk : 0<k) (below : k<p)
    (split : (X^k-C 1 : (ZMod p)[X]).Splits) : k∣p-1 :=
  period_dvd hk (fun h ↦ (not_le_of_gt below) (Nat.le_of_dvd hk h)) split

#print axioms period_dvd
#print axioms period_from_short
end Erdos478.PeriodWitness
