import CunninghamJonesLargeDivisorLayers
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Index

/-! The two-adic cyclotomic layer count is an index, monotone under divisibility of odd degrees. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Polynomial Subgroup UniqueFactorizationMonoid
open scoped Classical Polynomial
noncomputable section

theorem odd_layer_index {j : ℕ} (odd : Odd j) :
    binaryCount (cyclotomic j (ZMod 2))=(zpowers (ZMod.unitOfCoprime 2 odd.coprime_two_left)).index := by
  let : NeZero j := ⟨odd.pos.ne'⟩
  let u := ZMod.unitOfCoprime 2 odd.coprime_two_left
  have h := (zpowers u).index_mul_card
  rw [Nat.card_zpowers,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient] at h
  have order : orderOf u=orderOf (2:ZMod j) := by rw [←orderOf_units];simp [u]
  rw [odd_layer_count odd,←h,←order,Nat.mul_div_cancel _ (orderOf_pos u)]

theorem divisor_layer_dvd {d j : ℕ} (dvd : d∣j) (odd : Odd j) :
    binaryCount (cyclotomic d (ZMod 2))∣binaryCount (cyclotomic j (ZMod 2)) := by
  let : NeZero j := ⟨odd.pos.ne'⟩
  have od := odd.of_dvd_nat dvd
  let u := ZMod.unitOfCoprime 2 odd.coprime_two_left
  have map : ZMod.unitsMap dvd u=ZMod.unitOfCoprime 2 od.coprime_two_left := by
    apply Units.ext
    simp [u,ZMod.unitsMap_def,-ZMod.castHom_apply]
    exact map_ofNat (ZMod.castHom dvd (ZMod d)) 2
  have h := (zpowers u).index_map_dvd (ZMod.unitsMap_surjective dvd)
  rw [MonoidHom.map_zpowers,map] at h
  simpa only [odd_layer_index odd,odd_layer_index od] using h

theorem whole_degree_factor_count {j : ℕ} (odd : Odd j) :
    (localFactors j).card≤1+j.divisors.card*(j.totient/orderOf (2:ZMod j)) := by
  let : NeZero j := ⟨odd.pos.ne'⟩
  have jp := odd.pos
  have nz : (X^j-1:Binary)≠0 := by simpa using X_pow_sub_C_ne_zero jp (1:ZMod 2)
  have x : binaryCount X=1 := by simp [binaryCount,normalizedFactors_irreducible irreducible_X]
  have b := binary_factor_bound jp
  rw [binaryCount_mul X_ne_zero nz,x,←prod_cyclotomic_eq_X_pow_sub_one jp (ZMod 2),
    binaryCount_prod _ _ (fun d _ => cyclotomic_ne_zero d (ZMod 2))] at b
  have pos : 0<binaryCount (cyclotomic j (ZMod 2)) := by
    rw [odd_layer_index odd]
    exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have cap := sum_le_sum (s:=j.divisors) (fun d hd =>
    Nat.le_of_dvd pos (divisor_layer_dvd (Nat.dvd_of_mem_divisors hd) odd))
  rw [sum_const,nsmul_eq_mul,odd_layer_count odd] at cap
  exact b.trans (Nat.add_le_add_left cap 1)

#print axioms odd_layer_index
#print axioms divisor_layer_dvd
#print axioms whole_degree_factor_count
end
end CunninghamChain.JonesFactorCounting
