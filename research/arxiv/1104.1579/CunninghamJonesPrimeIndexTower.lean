import CunninghamJonesDyadicOrderLift
import CunninghamJonesLongFrobeniusOrbit
import CunninghamJonesTowerMargin

/-! Jones's predicted exception along a prime-power degree tower. -/
namespace CunninghamChain
open Polynomial JonesAuxiliary
open scoped Polynomial

private theorem degree_square_obstruction {t : ℕ} (ht : 11 ≤ t)
    (h : t*t ≡ t [MOD t*(t+1)]) : False := by
  have H := (h.of_dvd (dvd_mul_left (t+1) t)).add_right 1
  have eq : t*t+1=(t-1)*(t+1)+2 := by
    have := Nat.sub_add_cancel (show 1 ≤ t by omega)
    nlinarith only [this,congrArg (fun a => a*t) this]
  change (t*t+1)%(t+1)=(t+1)%(t+1) at H
  simp [eq,Nat.add_mod,Nat.mod_eq_of_lt (show 2<t+1 by omega)] at H

private theorem higher_tower {t : ℕ} (ht : 11 ≤ t) (hp : t.Prime)
    (ord : orderOf (2:ZMod (t^2))=t*(t-1)) (k : ℕ) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) (t^(k+2))).map (Int.castRingHom ℚ)) := by
  let b := t^(k+1)
  let j := t^(k+2)
  let m := jonesConstant t
  have jtb : j=t*b := by dsimp [j,b];rw [pow_succ _ (k+1),mul_comm]
  have hb : t ≤ b := by
    simpa only [b,pow_one] using Nat.pow_le_pow_right (n:=t) (by omega) (by omega : 1 ≤ k+1)
  have hj : 1 < j := by rw [jtb];nlinarith only [Nat.mul_le_mul ht (ht.trans hb)]
  have hm : 14 ≤ m := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ht
    dsimp [m,jonesConstant];omega
  have ho := hp.odd_of_ne_two (by omega)
  have hc : Nat.Coprime 2 t := ho.coprime_two_left
  have o : orderOf (2:ZMod j)=b*(t-1) := by
    simpa [j,b] using order_prime_power hp ho (by decide : 0<2) hc (by simpa using ord) k
  obtain ⟨deg,mon⟩ := jonesSumPolynomial_shape m j
  have Hmon := mon (by omega)
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast Hmon.isPrimitive).mp
  apply Hmon.irreducible_iff_natDegree.mpr
  refine ⟨fun H => by rw [H,natDegree_one] at deg;omega,?_⟩
  intro A B ha hB hab
  by_contra! nz
  have long := small_factor_of_order (p:=2) (show 2∣m from dvd_mul_right ..) hj
    (hc.pow_right _) ha hB hab
  simp only [Nat.cast_ofNat] at long
  rw [o,jtb] at long
  have eq : b*(t-1)+b=t*b := by
    rw [←Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1≤t),mul_comm]
  have sm : min A.natDegree B.natDegree ≤ b := by omega
  have bad (D : ℤ[X]) (hD : D.Monic) (ne : D.natDegree ≠ 0) (dd : D.natDegree ≤ b)
      (dv : D ∣ jonesSumPolynomial m j) : False := by
    have hd := Nat.pos_of_ne_zero ne
    have cp := (jones_factor_constant_congruence (by omega) (by omega) hD hd dv).1
    have c := jones_factor_constant_gt_one (by omega) hD dv hd
    have H := weighted_factor hm hD dv
    rw [jtb] at H
    obtain ⟨two,lim⟩ := small_factor_restrictions ht (ht.trans hb) dd c H
    have d2 : D.coeff 0=2 := by omega
    have cls := jones_constant_two_degree_class (by omega) ho (by omega) hD dv d2
    cases k with
    | zero => exact degree_square_obstruction ht (by simpa [j,pow_two] using cls)
    | succ l =>
      have low : t^2 ≤ t^(l+1+1) := Nat.pow_le_pow_right (by omega) (by omega)
      change t^(l+1+1)<100 at lim
      have large : 121 ≤ t^2 := by simpa [pow_two] using Nat.mul_le_mul ht ht
      omega
  rcases le_total A.natDegree B.natDegree with h|h
  · exact bad A ha nz.1 (by simpa [min_eq_left h] using sm) ⟨B,hab.symm⟩
  · exact bad B hB nz.2 (by simpa [min_eq_right h] using sm) ⟨A,by rw [mul_comm,hab]⟩

/-- On this entire degree tower, only exponent one gives a reducible Jones polynomial. -/
theorem jones_prime_index_tower (t a : ℕ) (ht : 11 ≤ t) (hp : t.Prime)
    (ord : orderOf (2:ZMod (t^2))=t*(t-1)) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) (t^a)).map (Int.castRingHom ℚ)) ↔ a≠1 := by
  cases a with
  | zero =>
    simp only [pow_zero,ne_eq,Nat.zero_ne_one,not_false_eq_true,iff_true]
    apply irreducible_of_degree_eq_one
    rw [degree_map_eq_of_injective Int.cast_injective]
    rw [degree_eq_natDegree ((jonesSumPolynomial_shape _ 1).2 (by decide)).ne_zero,
      (jonesSumPolynomial_shape _ 1).1]
    rfl
  | succ a =>
    cases a with
    | zero =>
      change Irreducible ((jonesSumPolynomial (jonesConstant t) (t^1)).map _) ↔ (1:ℕ)≠1
      simp only [pow_one,ne_self_iff_false,iff_false]
      intro hi
      have hr := (jones_rational_root_iff t t (by omega) (hp.odd_of_ne_two (by omega))
        (by omega) (by nlinarith) (-2)).mpr ⟨rfl,rfl⟩
      have he := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hi hr)
      rw [natDegree_map_eq_of_injective Int.cast_injective,(jonesSumPolynomial_shape _ _).1] at he
      change t=1 at he
      omega
    | succ k => exact ⟨fun _ => by omega,fun _ => higher_tower ht hp ord k⟩

/-- Here the odd part of the constant is 59 times 3033169. -/
theorem jones_twenty_nine_tower (a : ℕ) :
    Irreducible ((jonesSumPolynomial 357913942 (29^a)).map (Int.castRingHom ℚ)) ↔ a≠1 := by
  have ord : orderOf (2:ZMod (29^2))=812 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
    intro p hp hd
    have h := Nat.mem_primeFactors.mpr ⟨hp,hd,by decide⟩
    rw [show (812:ℕ).primeFactors={2,7,29} by decide +kernel] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
  exact jones_prime_index_tower 29 a (by decide) (by decide) ord

#print axioms jones_twenty_nine_tower
#print axioms jones_prime_index_tower
end CunninghamChain
