import CunninghamJonesFiniteFactorCensus
import CunninghamJonesDyadicSpecialization
import CunninghamJonesLargeDivisorLayers

/-! Closed factor count for the finite Jones family, including the exceptional residue at one. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial Finset UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

theorem finite_odd_part_census (a h d : ℕ) (odd : Odd d) :
    (normalizedFactors ((finiteModel (4*a+2) (2^h*d)).map embedTwo)).card=
      (∑ v∈d.divisors,v.totient/orderOf (2:ZMod v)) + (if h=0 then 0 else 1) := by
  let Y : Binary := X^d-1
  let S := (normalizedFactors Y).toFinset
  have ym : Y.Monic := by simpa [Y] using monic_X_pow_sub_C (1:ZMod 2) odd.pos.ne'
  have sf : Squarefree Y := (X_pow_sub_one_separable_iff.mpr (ZMod.natCast_ne_zero_iff_odd.mpr odd)).squarefree
  have count : S.card=∑ v∈d.divisors,v.totient/orderOf (2:ZMod v) := by
    rw [show S.card=binaryCount Y from Multiset.toFinset_card_of_nodup ((squarefree_iff_nodup_normalizedFactors ym.ne_zero).mp sf)]
    dsimp only [Y]
    rw [←prod_cyclotomic_eq_X_pow_sub_one odd.pos (ZMod 2),binaryCount_prod _ _ (fun v _ => cyclotomic_ne_zero v _)]
    exact Finset.sum_congr rfl (fun v hv => odd_layer_count (odd.of_dvd_nat (Nat.dvd_of_mem_divisors hv)))
  have none : (X:Binary)∉S := by
    intro hg
    have div := ((Polynomial.mem_normalizedFactors_iff ym.ne_zero).mp (Multiset.mem_toFinset.mp hg)).2.2
    have root := (dvd_iff_isRoot (a:=(0:ZMod 2)) (p:=Y)).mp (by simpa using div)
    simp [Y,IsRoot,zero_pow odd.pos.ne'] at root
  have one : (X-1:Binary)∈S := by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_normalizedFactors_iff ym.ne_zero).mpr
    refine ⟨by simpa using irreducible_X_sub_C (1:ZMod 2),by simpa using monic_X_sub_C (1:ZMod 2),?_⟩
    have div : (X-C (1:ZMod 2))∣Y := dvd_iff_isRoot.mpr (by simp [Y,IsRoot])
    simpa using div
  rw [count_finite_blocks (a:=a) (Nat.mul_pos (by positivity) odd.pos),finite_binary_support a h d odd,←count]
  change (insert X (if h=0 then S.erase (X-1) else S)).card = _
  split_ifs with z
  · rw [Finset.card_insert_of_notMem (fun hx => none (Finset.mem_of_mem_erase hx)),Finset.card_erase_of_mem one]
    have pos := Finset.card_pos.mpr ⟨_,one⟩
    omega
  · rw [Finset.card_insert_of_notMem none]

theorem odd_jones_dyadic_factor_count {t d : ℕ} (ot : Odd t) (od : Odd d) (h : ℕ) :
    (normalizedFactors (localJones t (2^h*d))).card=
      (∑ v∈d.divisors,v.totient/orderOf (2:ZMod v)) + (if h=0 then 0 else 1) := by
  obtain ⟨a,ha⟩ := jones_constant_two_mod_four ot
  rw [←(finite_jones_maps t (2^h*d)).1,ha]
  exact finite_odd_part_census a h d od

#print axioms finite_odd_part_census
#print axioms odd_jones_dyadic_factor_count
end
end CunninghamChain.JonesFactorCounting
