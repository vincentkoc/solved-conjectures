import CunninghamPairedExceptionalDivisor
import CunninghamPairedFactorialDivisor

/-! The local exponent of the fixed divisor, including prime seeds. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset

/-- At primitive odd primes the base multiplicity is floor(k/(q-1)).
A maximal lift modulo q squared contributes the factorial term. -/
noncomputable def exponent (k q : ℕ) : ℕ :=
  if q=2 ∨ orderOf (2:ZMod q)≠q-1 then 0 else
    let m := k/(q-1)
    if orderOf (2:ZMod (q^2))=q-1 then m else m+m.factorial.factorization q

theorem exponent_zero_large {q k : ℕ} (large : k+1<q) : exponent k q=0 := by
  have div : k/(q-1)=0 := Nat.div_eq_of_lt (by omega)
  simp [exponent,div]

theorem local_minimum (k : ℕ) {q : ℕ} (prime : q.Prime) :
    ∃ x : ℕ, 0<x ∧ x.Coprime q ∧ (prefixProduct k x).factorization q=exponent k q ∧
      ∀ y>0,exponent k q≤(prefixProduct k y).factorization q := by
  by_cases even : q=2
  · subst q
    have zero : levelHits 2 k 1=0 := by
      rw [level_at_one (by decide),show (2:ZMod 2)=0 by decide,orderOf_zero,Nat.div_zero]
    exact ⟨1,by decide,by simp,by simpa [exponent] using zero_value prime (by decide) zero,
      fun _ _ => by simp [exponent]⟩
  have odd : 2<q := by have := prime.two_le;omega
  by_cases full : orderOf (2:ZMod q)=q-1
  · rcases square_order_dichotomy prime odd full with flat|sq
    · have eq : exponent k q=k/(q-1) := by simp [exponent,even,full,flat]
      refine ⟨q+1,by omega,by simp, (flat_value prime odd full flat k).trans eq.symm,fun y yp => ?_⟩
      rw [eq,←flat_value prime odd full flat]
      exact flat_minimizer prime odd full flat k yp
    · have nf : orderOf (2:ZMod (q^2))≠q-1 := by rw [sq];nlinarith [Nat.sub_add_cancel (by omega : 1≤q)]
      have eq := ordinary_value prime odd full sq k
      have exactv : (prefixProduct k 1).factorization q=exponent k q := by simpa [exponent,even,full,nf] using eq
      exact ⟨1,by decide,by simp,exactv,fun y yp => exactv ▸ ordinary_minimizer prime odd full sq k yp⟩
  · obtain ⟨x,xp,cp,hx⟩ := nonprimitive_seed prime odd full
    exact ⟨x,xp,cp,by simpa [exponent,full] using zero_value prime xp (hx k),
      fun _ _ => by simp [exponent,full]⟩

theorem product_modEq {m x y : ℕ} (xp : 0<x) (yp : 0<y) (eq : x ≡ y [MOD m]) (k : ℕ) :
    prefixProduct k x ≡ prefixProduct k y [MOD m] := by
  rw [←ZMod.natCast_eq_natCast_iff] at eq ⊢
  simp only [prefixProduct,Nat.cast_prod,Nat.cast_mul,first_mod,second_mod xp,second_mod yp,eq]

theorem valuation_congr {q x y v : ℕ} (prime : q.Prime) (xp : 0<x) (yp : 0<y)
    (eq : x ≡ y [MOD q^(v+1)]) (k : ℕ) (hy : (prefixProduct k y).factorization q=v) :
    (prefixProduct k x).factorization q=v := by
  have cong := product_modEq xp yp eq k
  have iff_dvd (a : ℕ) (ha : a≤v+1) :
      a≤(prefixProduct k x).factorization q ↔ a≤v := by
    rw [←hy,←prime.pow_dvd_iff_le_factorization (prefix_pos k xp).ne',
      ←prime.pow_dvd_iff_le_factorization (prefix_pos k yp).ne']
    exact cong.dvd_iff (pow_dvd_pow q ha)
  have lower := (iff_dvd v (by omega)).mpr le_rfl
  have upper := (iff_dvd (v+1) le_rfl).mp
  omega

#print axioms local_minimum
#print axioms valuation_congr
end CunninghamChain.PairedFixedDivisor
