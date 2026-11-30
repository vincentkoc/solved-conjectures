import CunninghamJonesCyclotomicLayerCounts
import CunninghamJonesDyadicOrderLift

/-! A single order test modulo the square controls every cyclotomic layer in the tower. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

def fullBase (q : ℕ) : Prop := q.Prime ∧ Odd q ∧ orderOf (2:ZMod (q^2))=q*(q-1)

private theorem order_modEq (m k : ℕ) : orderOf (2:ZMod m)∣k ↔ 2^k ≡ 1 [MOD m] := by
  rw [orderOf_dvd_iff_pow_eq_one,←ZMod.natCast_eq_natCast_iff]
  simp

theorem full_base_order {q : ℕ} (ok : fullBase q) : orderOf (2:ZMod q)=q-1 := by
  obtain ⟨hp,odd,ord⟩ := ok
  let r := orderOf (2:ZMod q)
  have cop := odd.coprime_two_left
  have cap : r∣q-1 := (order_modEq q _).mpr (by simpa [Nat.totient_prime hp] using Nat.ModEq.pow_totient cop)
  have pos : 0<r := Nat.pos_of_dvd_of_pos cap (by have := hp.two_le;omega)
  have ret := ((order_modEq q r).mp (dvd_refl _)).symm.dvd'
  let : Fact q.Prime := ⟨hp⟩
  have x : 1<2^r := Nat.one_lt_pow pos.ne' (by decide)
  have free : ¬q∣2^r := fun div => hp.coprime_iff_not_dvd.mp ((cop.symm).pow_right r) div
  have lte := padicValNat.pow_sub_pow odd x ret free hp.ne_zero
  simp only [one_pow,padicValNat.self hp.one_lt] at lte
  have nonzero : 2^r-1≠0 := by omega
  have one : 1≤padicValNat q (2^r-1) := (padicValNat_dvd_iff_le nonzero).mp (by simpa using ret)
  have nz : (2^r)^q-1≠0 := by have := Nat.one_lt_pow hp.ne_zero x;omega
  have high : q^2∣(2^r)^q-1 := (padicValNat_dvd_iff_le nz).mpr (by omega)
  have mult : q*(q-1)∣r*q := by
    rw [←ord,order_modEq]
    exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr (by simpa [pow_mul] using high)).symm
  have lower := Nat.le_of_dvd (Nat.mul_pos pos hp.pos) mult
  have upper := Nat.le_of_dvd (show 0<q-1 by have := hp.two_le;omega) cap
  exact Nat.le_antisymm upper ((Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_comm q (q-1)] using lower) hp.pos))

theorem full_base_layers {q : ℕ} (ok : fullBase q) (e : ℕ) :
    binaryCount (cyclotomic (q^e) (ZMod 2))=1 := by
  have cop : (2:ℕ).Coprime (q^e) := ok.2.1.coprime_two_left.pow_right e
  let : NeZero ((q^e:ℕ):ZMod 2) :=
    ⟨fun h => Nat.prime_two.coprime_iff_not_dvd.mp cop ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have nod := (squarefree_iff_nodup_normalizedFactors (cyclotomic_ne_zero (q^e) (ZMod 2))).mp
    (squarefree_cyclotomic (q^e) (ZMod 2))
  have count := normalizedFactors_cyclotomic_card (p:=2) (f:=1) (K:=ZMod 2) (by decide) cop
  rw [Multiset.toFinset_card_of_nodup nod,←orderOf_units,ZMod.coe_unitOfCoprime] at count
  simp only [pow_one,Nat.cast_ofNat] at count
  unfold binaryCount
  rw [count]
  have eq : orderOf (2:ZMod (q^e))=(q^e).totient := by
    match e with
    | 0 =>
      simp only [pow_zero, Nat.totient_one]
      apply Nat.dvd_one.mp
      apply (order_modEq _ _).2
      simp [Nat.ModEq]
    | 1 => rw [pow_one,Nat.totient_prime ok.1];exact full_base_order ok
    | k+2 =>
      rw [Nat.totient_prime_pow_succ ok.1]
      exact JonesAuxiliary.order_prime_power ok.1 ok.2.1 (by decide : 0<2) ok.2.1.coprime_two_left (by simpa using ok.2.2) k
  rw [eq,Nat.div_self (Nat.totient_pos.mpr (pow_pos ok.1.pos _))]

theorem full_tower_factor_bound {q : ℕ} (ok : fullBase q) (e : ℕ) :
    (localFactors (q^e)).card≤e+2 := by
  have jp := pow_pos ok.1.pos e
  have nz : (X^(q^e)-1:Binary)≠0 := by simpa using X_pow_sub_C_ne_zero jp (1:ZMod 2)
  have h := binary_factor_bound jp
  rw [binaryCount_mul X_ne_zero nz,show binaryCount X=1 by simp [binaryCount,normalizedFactors_irreducible irreducible_X],
    ←prod_cyclotomic_eq_X_pow_sub_one jp (ZMod 2),binaryCount_prod _ _ (fun d _ => cyclotomic_ne_zero d _),
    Nat.sum_divisors_prime_pow (f:=fun d => binaryCount (cyclotomic d (ZMod 2))) ok.1] at h
  simp only [full_base_layers ok,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one] at h
  omega

#print axioms full_base_order
#print axioms full_base_layers
#print axioms full_tower_factor_bound
end
end CunninghamChain.JonesFactorCounting
