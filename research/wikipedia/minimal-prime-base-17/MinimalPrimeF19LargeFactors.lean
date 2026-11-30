import MinimalPrimeF19FreshFactors
import Mathlib.Data.Nat.GCD.BigOperators

/-! # A large prime factor persistent on an exponent progression -/

namespace MinimalPrime.F19Blocks

theorem large_prime (Y a d : ℕ) (hd : 0<d) :
    ∃ b q : ℕ, q.Prime ∧ Y<q ∧ q ∣ term (a+d*b) := by
  classical
  let s := (Finset.range (Y+1)).filter (fun l : ℕ => l.Prime ∧ l≠17)
  let A := ∏ l ∈ s, l
  have info {l : ℕ} (hl : l∈s) : l.Prime ∧ l≠17 := (Finset.mem_filter.mp hl).2
  have pos : 0<A := Finset.prod_pos fun l hl => (info hl).1.pos
  have h17 : Nat.Prime 17 := by decide
  have cop : Nat.Coprime 17 A := Nat.Coprime.prod_right fun l hl =>
    (h17.coprime_iff_not_dvd).mpr (fun h => (info hl).2 (((Nat.prime_dvd_prime_iff_eq h17 (info hl).1).mp h).symm))
  obtain ⟨b,q,hq,avoid,dv⟩ := fresh_prime pos cop hd a
  have neq : q≠17 := by
    rintro rfl
    exact (h17.coprime_iff_not_dvd.mp (term_coprime _)) dv
  refine ⟨b,q,hq,?_,dv⟩
  by_contra! small
  have mem : q∈s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hq,neq⟩
  exact avoid (Finset.dvd_prod_of_mem (fun l : ℕ => l) mem)

theorem stable_large_prime (Y a d : ℕ) (hd : 0<d) :
    ∃ b h q : ℕ, 0<h ∧ q.Prime ∧ Y<q ∧ ∀ t : ℕ, q ∣ term (a+d*(b+h*t)) := by
  obtain ⟨b,q,hq,large,dv⟩ := large_prime Y a d hd
  have cop : Nat.Coprime 17 q := (term_coprime (a+d*b)).of_dvd_right dv
  let h := (16*q).totient
  refine ⟨b,h,q,Nat.totient_pos.mpr (by have := hq.pos; positivity),hq,large,?_⟩
  intro t
  have per := term_period cop (a+d*b) (d*t)
  have eq : a+d*(b+h*t)=a+d*b+(16*q).totient*(d*t) := by dsimp [h]; ring
  rw [eq]
  exact (per.dvd_iff (dvd_refl _)).mpr dv

end MinimalPrime.F19Blocks

#print axioms MinimalPrime.F19Blocks.large_prime
#print axioms MinimalPrime.F19Blocks.stable_large_prime
