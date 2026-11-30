import CunninghamJonesBinaryReductionCount
import CunninghamJonesSmoothOrders
import Mathlib.Algebra.Squarefree.Basic

/-! Each cyclotomic layer contributes boundedly many binary factors on fixed odd prime supports. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

theorem cyclotomic_layer_bound {s d : ℕ} (hs : 0<s) (hd : 0<d) (odd : Odd d)
    (cover : ∀ p∈d.primeFactors,p∣2^s-1) :
    binaryCount (cyclotomic d (ZMod 2))≤2^s-1 := by
  have cop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr odd
  let u := ZMod.unitOfCoprime 2 cop
  let r := orderOf u
  have rp : 0<r := orderOf_pos u
  have ret : 2^r ≡ 1 [MOD d] := by
    have h := congrArg (fun x : (ZMod d)ˣ => (x:ZMod d)) (pow_orderOf_eq_one u)
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [r,u,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,Units.val_one,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using h
  have budget := Nat.le_of_dvd (by have := Nat.one_lt_pow hs.ne' (by decide : 1<2);exact Nat.mul_pos (by omega) rp)
    (smooth_return_dvd hs rp hd odd cover ret)
  let : NeZero (d:ZMod 2) := ⟨fun h => Nat.prime_two.coprime_iff_not_dvd.mp cop ((ZMod.natCast_eq_zero_iff d 2).mp h)⟩
  have nod := (squarefree_iff_nodup_normalizedFactors (cyclotomic_ne_zero d (ZMod 2))).mp
    (squarefree_cyclotomic d (ZMod 2))
  have n := normalizedFactors_cyclotomic_card (p:=2) (f:=1) (K:=ZMod 2) (by decide) cop
  rw [Multiset.toFinset_card_of_nodup nod] at n
  change (normalizedFactors (cyclotomic d (ZMod 2))).card≤_
  rw [n]
  simp only [pow_one]
  change d.totient/r≤2^s-1
  exact Nat.div_le_of_le_mul (d.totient_le.trans (by simpa [Nat.mul_comm] using budget))

theorem smooth_factor_count {j s : ℕ} (hj : 0<j) (hs : 0<s) (odd : Odd j)
    (cover : ∀ p∈j.primeFactors,p∣2^s-1) :
    (localFactors j).card≤1+(2^s-1)*j.divisors.card := by
  have nz : (X^j-1:Binary)≠0 := by simpa using X_pow_sub_C_ne_zero hj (1:ZMod 2)
  have x : binaryCount X=1 := by simp [binaryCount,normalizedFactors_irreducible irreducible_X]
  have b := binary_factor_bound hj
  rw [binaryCount_mul X_ne_zero nz,x,←prod_cyclotomic_eq_X_pow_sub_one hj (ZMod 2),
    binaryCount_prod _ _ (fun d _ => cyclotomic_ne_zero d (ZMod 2))] at b
  apply b.trans
  apply Nat.add_le_add_left
  calc _ ≤ ∑ _∈j.divisors,(2^s-1) := by
             apply sum_le_sum
             intro d mem
             have div := Nat.dvd_of_mem_divisors mem
             exact cyclotomic_layer_bound hs (Nat.pos_of_mem_divisors mem) (odd.of_dvd_nat div) (fun p hp =>
               cover p ((Nat.primeFactors_mono div hj.ne') hp))
       _ = _ := by simp [Nat.mul_comm]

#print axioms cyclotomic_layer_bound
#print axioms smooth_factor_count
end
end CunninghamChain.JonesFactorCounting
