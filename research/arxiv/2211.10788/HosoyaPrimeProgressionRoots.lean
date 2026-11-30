import Mathlib

/-! Count the primitive roots of unity seen by a prime modulus. -/
namespace Arxiv.«2211.10788».PrimeIndexSeparation
open Polynomial Finset
open scoped Polynomial

theorem primitive_card {p n : ℕ} [Fact p.Prime] (hn : 0<n) :
    (primitiveRoots n (ZMod p)).card = if n∣p-1 then n.totient else 0 := by
  classical
  split_ifs with h
  · obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
    have card : Nat.card (ZMod p)ˣ = p-1 := by
      rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime Fact.out]
    let x := g^(orderOf g/n)
    have xo : orderOf x=n := orderOf_pow_orderOf_div
      (by rw [hg,card]; have := (Fact.out : p.Prime).two_le;omega)
      (by rwa [hg,card])
    have root : IsPrimitiveRoot (x:(ZMod p)) n := by
      apply IsPrimitiveRoot.coe_units_iff.mpr
      rw [←xo]
      exact IsPrimitiveRoot.orderOf x
    exact root.card_primitiveRoots
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x mem
    have root := (mem_primitiveRoots hn).mp mem
    exact h (root.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one (root.isUnit hn.ne').ne_zero))

theorem cyclotomic_residues {p n : ℕ} [Fact p.Prime] (hn : 0<n) (large : n<p) :
    Nat.card {x : ZMod p // (cyclotomic n ℤ).eval₂ (Int.castRingHom _) x=0} =
      if n∣p-1 then n.totient else 0 := by
  classical
  let : NeZero (n:ZMod p) := ⟨fun h =>
    Nat.not_dvd_of_pos_of_lt hn large ((ZMod.natCast_eq_zero_iff ..).mp h)⟩
  have test (x : ZMod p) : (cyclotomic n ℤ).eval₂ (Int.castRingHom _) x=0 ↔ x∈primitiveRoots n (ZMod p) := by
    rw [←eval_map,show (cyclotomic n ℤ).map (Int.castRingHom (ZMod p))=cyclotomic n (ZMod p) by
      exact map_cyclotomic_int n (ZMod p)]
    exact isRoot_cyclotomic_iff.trans (mem_primitiveRoots hn).symm
  let equiv := Equiv.subtypeEquivRight test
  rw [Nat.card_congr equiv,Nat.card_eq_fintype_card,Fintype.card_coe,primitive_card hn]

#print axioms primitive_card
#print axioms cyclotomic_residues
end Arxiv.«2211.10788».PrimeIndexSeparation
