import HosoyaPrimeAtomEulerBound
import HosoyaPrimeAtomObstruction

/-! A reduced residue family preserving the local gcd and excluding
all additional prime divisors up to the chosen cutoff. -/
namespace Arxiv.«2211.10788».PrimeGcdAtoms
open Finset Filter Real IndexDivisors ShiftedGcdLaw ShiftedPrimeTails
noncomputable section

def candidates (A a c B : ℕ) := combine (coprime_roughProduct A B) {a} (sifted (roughProduct A B) c)

theorem candidate_card {A a : ℕ} (lt : a<A) (c B : ℕ) :
    (candidates A a c B).card=(sifted (roughProduct A B) c).card := by
  rw [candidates,combine_card (T:=sifted (roughProduct A B) c) (coprime_roughProduct A B) (singleton_subset_iff.mpr (mem_range.mpr lt)) (filter_subset ..),card_singleton,one_mul]

theorem candidate_properties {A a c B v : ℕ} (ap : 0<A) (au : a.Coprime A)
    (hv : v∈candidates A a c B) :
    v<A*roughProduct A B ∧ v.Coprime (A*roughProduct A B) ∧
      v ≡ a [MOD A] ∧ (v+c).Coprime (roughProduct A B) := by
  obtain ⟨lt,b,hb,i,hi,e,f⟩ := combine_bounds ap (roughProduct_pos A B) (coprime_roughProduct A B) hv
  obtain rfl := mem_singleton.mp hb
  obtain ⟨ip,ic⟩ := (mem_filter.mp hi).2
  exact ⟨lt,Nat.coprime_mul_iff_right.mpr ⟨e.gcd_eq.trans au,f.gcd_eq.trans ip⟩,e,
    (f.add_right c).gcd_eq.trans ic⟩

theorem candidate_good {A a B k p c r d : ℕ} (ap : 0<A) (ret : A∣Nat.fib A)
    (lt : a<A) (au : a.Coprime A) (pad : k^2∣A) (kp : 0<k) (pp : p.Prime)
    (localHit : clipped A c r d a=k)
    (hit : p%(A*roughProduct A B)∈candidates A a c B) :
    value c r d p=k ∨ ∃ q∈commonPrimes c r d p,B≤q := by
  let P := roughProduct A B
  have eq : p ≡ p%(A*P) [MOD A*P] := (Nat.mod_modEq ..).symm
  obtain ⟨_,_,cl,unit⟩ := candidate_properties ap au hit
  have red : p%A=a := by
    have e := (eq.of_dvd (dvd_mul_right A P)).trans cl
    exact Eq.trans (show p%A=a%A from e) (Nat.mod_eq_of_lt lt)
  have per := (closed_period ret c r d).map_mod_nat p
  rw [red,localHit] at per
  have cpr := (eq.of_dvd (dvd_mul_left P A)).add_right c
  by_cases ok : value c r d p=k
  · exact Or.inl ok
  · exact Or.inr (rough_mismatch pad kp pp per.symm (cpr.gcd_eq.trans unit) ok)

#print axioms candidate_card
#print axioms candidate_good
end
end Arxiv.«2211.10788».PrimeGcdAtoms
