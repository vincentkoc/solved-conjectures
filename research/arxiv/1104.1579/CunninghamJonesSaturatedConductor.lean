import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind

/-! A nonzero conductor and saturation by two force the power-order exponent to be odd. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial Algebra NumberField Ideal
open scoped NumberField
noncomputable section

theorem exponent_odd_of_two_saturation {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (con : ∃ D : ℤ, D≠0 ∧ (D:𝓞 K)∈conductor ℤ θ)
    (sat : ∀ x : 𝓞 K, 2*x∈Algebra.adjoin ℤ {θ} → x∈Algebra.adjoin ℤ {θ}) :
    ¬2∣RingOfIntegers.exponent θ := by
  let I := under ℤ (conductor ℤ θ)
  have mem (k : ℤ) : k∈I ↔ (k:𝓞 K)∈conductor ℤ θ := Iff.rfl
  obtain ⟨D,dn,hD⟩ := con
  have nz : I≠⊥ := by
    intro hi
    have hh := (mem D).mpr hD
    exact dn (by simpa [hi] using hh)
  let e := RingOfIntegers.exponent θ
  have pos : 0<e := Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I:=I)).not.mpr nz)
  have eg : (e:ℤ)∈I := Ideal.absNorm_mem I
  rintro ⟨d,eqn⟩
  change e=2*d at eqn
  have dg : (d:ℤ)∈I := by
    apply (mem _).mpr
    apply mem_conductor_iff.mpr
    intro x
    apply sat
    have h := mem_conductor_iff.mp ((mem _).mp eg) x
    simpa only [eqn,Nat.cast_mul,Nat.cast_ofNat,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,mul_assoc] using h
  have sp := Int.ideal_span_absNorm_eq_self I
  change span {(e:ℤ)}=I at sp
  rw [←sp,Ideal.mem_span_singleton] at dg
  have dvd := Int.natCast_dvd_natCast.mp dg
  have := Nat.le_of_dvd (by omega : 0<d) dvd
  omega

#print axioms exponent_odd_of_two_saturation
end
end CunninghamChain.JonesFactorCounting
