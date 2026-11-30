import BunyakovskyPolynomialResidues

/-! # Removing fixed small primes before sieving the progression -/

open Finset Polynomial
namespace Bunyakovsky.AlmostPrimeValues

/-- One progression avoids all primes through H, with step invertible at
every larger prime. -/
theorem small_prime_progression (f : ℤ[X]) (hs : SchinzelCondition {f}) (H : ℕ) :
    ∃ b W : ℕ, 0 < W ∧
      (∀ p, p.Prime → p ≤ H → ∀ t : ℕ, ¬(p:ℤ) ∣ f.eval (b+W*(t:ℤ))) ∧
      (∀ p, p.Prime → H < p → ¬ p ∣ W) := by
  classical
  let P := H.primesLE
  let W := ∏ p ∈ P, p
  have hP {p} (hp : p ∈ P) := Nat.prime_of_mem_primesLE hp
  have hw : 0 < W := prod_pos (fun _ hi ↦ (hP hi).pos)
  let g (p : ℕ) := if h : p.Prime then (hs p h).choose else 0
  have hg {p : ℕ} (hp : p.Prime) : ¬(p:ℤ) ∣ f.eval (g p : ℤ) := by
    simpa [g,hp] using (hs p hp).choose_spec f (mem_singleton_self _)
  let b := Nat.chineseRemainderOfFinset g id P (fun _ hi ↦ (hP hi).ne_zero)
    (fun _ hx _ hy hxy ↦ (Nat.coprime_primes (hP hx) (hP hy)).mpr hxy)
  refine ⟨b.val,W,hw,?_,?_⟩
  · intro p hp hsmall t hdiv
    have hm : p ∈ P := Nat.mem_primesLE.mpr ⟨hsmall,hp⟩
    have hd : p ∣ W := dvd_prod_of_mem id hm
    have ht' : b.val+W*t ≡ g p [MOD p] := calc
      _ ≡ b.val+0 [MOD p] := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd t)).add_left _
      _ ≡ g p [MOD p] := by simpa using b.property p hm
    let a : ℤ := (b.val+W*t : ℕ)
    have hdiff : (p:ℤ) ∣ f.eval (g p:ℤ) - f.eval a :=
      (Nat.modEq_iff_dvd.mp ht').trans (Polynomial.sub_dvd_eval_sub _ _ f)
    have ha : (p:ℤ) ∣ f.eval a := by simpa [a] using hdiv
    exact hg hp ((dvd_sub_left ha).mp hdiff)
  · intro p hp hlarge
    exact hp.prime.not_dvd_finsetProd fun l hl hl' ↦
      hlarge.not_ge ((Nat.prime_dvd_prime_iff_eq hp (hP hl)).mp hl' ▸ Nat.le_of_mem_primesLE hl)

end Bunyakovsky.AlmostPrimeValues

#print axioms Bunyakovsky.AlmostPrimeValues.small_prime_progression
