import HosoyaExceptionalValuationMass

/-! A site lacks a dominant prime precisely when its square divides the
whole product. Thus the exceptional set can be found without factoring. -/
namespace Arxiv.«2211.10788».WindowRank
open Finset

theorem exceptional_iff_square_dvd {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (f : ι → ℕ) (pos : ∀ u∈T,f u≠0) {u : ι} (hu : u∈T) :
    u∈exceptional T f ↔ (f u)^2∣∏ v∈T,f v := by
  classical
  let E := T.erase u
  have nz (v : ι) (hv : v∈E) := pos v (mem_erase.mp hv).2
  have equivalence : ¬ HasDominantPrime T f u ↔ f u∣∏ v∈E,f v := by
    rw [←Nat.factorization_le_iff_dvd (pos u hu) (prod_ne_zero_iff.mpr nz)]
    constructor
    · intro none p
      rw [Nat.factorization_prod_apply nz]
      by_cases prime : p.Prime
      · exact le_of_not_gt (fun more => none ⟨p,prime,more⟩)
      · simp [Nat.factorization_eq_zero_of_not_prime _ prime]
    · rintro le ⟨p,_,more⟩
      have coord := le p
      rw [Nat.factorization_prod_apply nz] at coord
      exact more.not_ge coord
  rw [exceptional,mem_filter,and_iff_right hu,equivalence,←prod_erase_mul T f hu,pow_two]
  exact (Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero (pos u hu))).symm

#print axioms exceptional_iff_square_dvd
end Arxiv.«2211.10788».WindowRank
