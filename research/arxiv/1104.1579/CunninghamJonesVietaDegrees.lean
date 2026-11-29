import CunninghamJonesVietaCoefficientCount
import CunninghamJonesQuarticSextic

/-! Sharp examples for the Carmichael condition and an unrestricted degree
obstruction at Jones parameter fifteen. -/
namespace CunninghamChain.JonesVieta
open ArithmeticFunction Polynomial

private theorem divides_exponent {R : Type*} [Monoid R] {z : R} {T d n : ℕ} (ht : 0<T)
    (hd : d∣T) (per : z^T=1) (test : ∀ i : Fin T, z^i.val=1 → d∣i.val) (eq : z^n=1) : d∣n := by
  have rem : z^(n%T)=1 := by
    calc
      z^(n%T)=z^(n%T+T*(n/T)) := by rw [pow_add,pow_mul,per,one_pow,mul_one]
      _ = 1 := by rwa [Nat.mod_add_div]
  have h := test ⟨_,Nat.mod_lt n ht⟩ rem
  simpa only [Nat.mod_add_div] using dvd_add h (dvd_mul_of_dvd_left hd (n/T))

private abbrev certificate (u : ℕ) : Prop :=
  let z := (u:ZMod (21846/u))^2
  let w := (u:ZMod 21845)
  (z^165=1 ∧ ∀ i : Fin 165, z^i.val=1 → 5∣i.val) ∧
  (w^256=1 ∧ ∀ i : Fin 256, w^i.val=1 → 16∣i.val)

private theorem table {u : ℕ} (hu : 1<u) (small : u*u≤21846) (div : u∣21846) : certificate u := by
  have bound : u<148 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  have factors : ∀ x : Fin 148, 1<x.val → x.val∣21846 →
      x.val=2 ∨ x.val=3 ∨ x.val=6 ∨ x.val=11 ∨ x.val=22 ∨ x.val=33 ∨ x.val=66 := by decide +kernel
  rcases factors ⟨u,bound⟩ hu div with h|h|h|h|h|h|h <;>
    change u=_ at h <;> subst u <;> decide +kernel

/-- At t=15 every reducible positive degree is 15 modulo 80, even without any
condition on its common divisor with the Carmichael exponent. -/
theorem fifteen_degree {j : ℕ} (hj : 0<j)
    (red : ¬Irreducible ((jonesSumPolynomial (jonesConstant 15) j).map (Int.castRingHom ℚ))) :
    j%80=15 := by
  change ¬Irreducible ((jonesSumPolynomial 21846 j).map (Int.castRingHom ℚ)) at red
  obtain ⟨c,hc,size,div,pow⟩ := jones_reducible_implies_small_divisor (by decide) hj red
  have prev := (table hc size div).2
  have exp := divides_exponent (by decide : 0<256) (by decide : 16∣256) prev.1 prev.2 pow
  have five {u v : ℕ} (hu : 1<u) (le : u≤v) (prod : u*v=21846) (sq : ((u:ZMod v)^2)^j=1) : 5∣j := by
    have dvd : u∣21846 := prod ▸ dvd_mul_right ..
    have size := prod ▸ Nat.mul_le_mul_left u le
    have hv : 21846/u=v := prod ▸ Nat.mul_div_cancel_left v (by omega : 0<u)
    have check := (table hu size dvd).1
    rw [hv] at check
    exact divides_exponent (by decide : 0<165) (by decide : 5∣165) check.1 check.2 sq
  obtain ⟨u,v,hu,hv,prod,_,a,b⟩ := jones_reducible_constant_split (by decide) hj red
  have d : 5∣j := (le_total u v).elim (fun h => five hu h prod a)
    (fun h => five hv h ((mul_comm v u).trans prod) b)
  omega

theorem fifteen_outside : ¬exceptional (jonesConstant 15) := by
  rintro ⟨_,j,hj,small,red⟩
  have residue := fifteen_degree hj red
  have five : 5∣j := by omega
  have p := carmichael_pow_of_prime_ne_two 1 (by decide : Nat.Prime 11) (by decide)
  rw [pow_one] at p
  have ce : carmichael 11=10 := p.trans (by decide)
  have dd := carmichael_dvd (by decide : 11∣jonesConstant 15)
  rw [ce] at dd
  have bad : 5∣2 := (Nat.dvd_gcd five ((by decide : 5∣10).trans dd)).trans small
  exact (by decide : ¬5∣2) bad

theorem fifteen_witness : ¬Irreducible ((jonesSumPolynomial (jonesConstant 15) 15).map
    (Int.castRingHom ℚ)) := by
  intro hi
  have root := (jones_rational_root_iff 15 15 (by decide) (by decide) (by decide)
    (by decide) (-2)).mpr ⟨rfl,rfl⟩
  have hd := Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_eq_one_of_irreducible_of_root hi root)
  rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,(jonesSumPolynomial_shape ..).1] at hd
  exact (by decide : (15:ℕ)≠1) hd

#print axioms fifteen_degree
#print axioms fifteen_outside
#print axioms fifteen_witness
private theorem lambda_three : carmichael 3 = 2 := by
  have h := carmichael_pow_of_prime_ne_two 1 (by decide : Nat.Prime 3) (by decide)
  rw [pow_one] at h
  exact h.trans (by decide)

private theorem lambda_twelve : carmichael 12=2 := by
  have h := carmichael_mul (by decide : Nat.Coprime 4 3)
  have four : carmichael 4=2 := carmichael_two_pow_of_le_two (by decide : 2≤2)
  change carmichael 12=_ at h
  rw [h,four,lambda_three]; decide

private theorem lambda_twenty_one : carmichael 21=6 := by
  have h := carmichael_mul (by decide : Nat.Coprime 3 7)
  have seven := carmichael_pow_of_prime_ne_two 1 (by decide : Nat.Prime 7) (by decide)
  rw [pow_one] at seven
  change carmichael 21=_ at h
  rw [h,lambda_three,seven]; decide

/-- At gcd three the reducible cubic at 21 has no reciprocal square pair. -/
theorem gcd_three_counterexample :
    Nat.gcd 3 (carmichael 21)=3 ∧
    ¬Irreducible ((jonesSumPolynomial 21 3).map (Int.castRingHom ℚ)) ∧
    ¬∃ u v : ℕ, 1<u ∧ u≤v ∧ u*v=21 ∧ u^2 ≡ 1 [MOD v] := by
  refine ⟨by rw [lambda_twenty_one]; decide,?_,?_⟩
  · intro hi
    have root : IsRoot ((jonesSumPolynomial 21 3).map (Int.castRingHom ℚ)) (-3) := by
      norm_num [IsRoot,jonesSumPolynomial,Finset.sum_range_succ,Polynomial.map_add,eval_add]
    have hd := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hi root)
    rw [natDegree_map_eq_of_injective Int.cast_injective,(jonesSumPolynomial_shape ..).1] at hd
    exact (by decide : (3:ℕ)≠1) hd
  · rintro ⟨u,v,hu,le,prod,pow⟩
    have us : u≤4 := by
      by_contra! h
      have hu5 : 5≤u := by omega
      have hv : 5≤v := hu5.trans le
      nlinarith only [prod,Nat.mul_le_mul hu5 hv]
    interval_cases u <;> (try omega)
    have hv : v=7 := by omega
    subst v
    exact (by decide : ¬(3^2 ≡ 1 [MOD 7])) pow

#print axioms gcd_three_counterexample

/-- The reducible quartic at 12 enters under the Carmichael condition. -/
theorem gcd_two_example : Nat.gcd 4 (carmichael 12)=2 ∧ Nat.gcd 4 (Nat.totient 12)=4 ∧
    ¬Irreducible ((jonesSumPolynomial 12 4).map (Int.castRingHom ℚ)) := by
  refine ⟨by rw [lambda_twelve]; decide,by decide,?_⟩
  exact fun hi => (jones_quartic_irreducible_iff (by decide)).mp hi rfl

#print axioms gcd_two_example
end CunninghamChain.JonesVieta
