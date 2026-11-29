import Mathlib

/-! A common bound on all primewise duplicate valuations controls both
the least common multiple and the sites with no dominant prime. -/
namespace Arxiv.«2211.10788».WindowRank
open Finset
noncomputable section
open scoped Classical

variable {ι : Type*} [DecidableEq ι]

def HasDominantPrime (T : Finset ι) (f : ι → ℕ) (u : ι) : Prop :=
  ∃ p : ℕ,p.Prime ∧ (∑ v∈T.erase u,(f v).factorization p)<(f u).factorization p

def exceptional (T : Finset ι) (f : ι → ℕ) := T.filter fun u => ¬HasDominantPrime T f u

/-- Each prime has some anchor site. The valuation left after dropping
that site is bounded by the corresponding valuation of one integer B. -/
def RemainingBound (T : Finset ι) (f : ι → ℕ) (B : ℕ) : Prop :=
  T.Nonempty → ∀ p : ℕ,p.Prime → ∃ u∈T, (∑ v∈T.erase u,(f v).factorization p)≤B.factorization p

theorem product_dvd_lcm_mul (T : Finset ι) (f : ι → ℕ) (B : ℕ) (bp : B≠0)
    (pos : ∀ u∈T,f u≠0) (bound : RemainingBound T f B) :
    (∏ u∈T,f u)∣T.lcm f*B := by
  rcases T.eq_empty_or_nonempty with e|ne
  · simp [e]
  have ln := Finset.lcm_ne_zero_iff.mpr pos
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr pos) (mul_ne_zero ln bp)).mp
  intro p
  by_cases pp : p.Prime
  · obtain ⟨u,hu,cap⟩ := bound ne p pp
    have one := (Nat.factorization_le_iff_dvd (pos u hu) ln).mpr (Finset.dvd_lcm hu) p
    rw [Nat.factorization_prod_apply pos,Nat.factorization_mul ln bp,Finsupp.add_apply,
      ←sum_erase_add T _ hu]
    exact Nat.add_le_add cap one |>.trans_eq (Nat.add_comm ..)
  · simp [Nat.factorization_eq_zero_of_not_prime _ pp]

theorem exceptional_product_dvd (T : Finset ι) (f : ι → ℕ) (B : ℕ) (bp : B≠0)
    (pos : ∀ u∈T,f u≠0) (bound : RemainingBound T f B) :
    (∏ u∈exceptional T f,f u)∣B^2 := by
  have sub : exceptional T f⊆T := filter_subset ..
  have enz (u : ι) (h : u∈exceptional T f) := pos u (sub h)
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr enz) (pow_ne_zero _ bp)).mp
  intro p
  by_cases pp : p.Prime
  · rw [Nat.factorization_prod_apply enz,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    rcases T.eq_empty_or_nonempty with e|ne
    · simp [exceptional,e]
    obtain ⟨u,hu,cap⟩ := bound ne p pp
    by_cases bad : u∈exceptional T f
    · have nd := (mem_filter.mp bad).2
      have lo : (f u).factorization p≤∑ v∈T.erase u,(f v).factorization p :=
        le_of_not_gt (fun more => nd ⟨p,pp,more⟩)
      have tot := sum_le_sum_of_subset_of_nonneg (f:=fun v => (f v).factorization p) sub (by intros;omega)
      rw [←sum_erase_add T _ hu] at tot
      omega
    · have smaller : exceptional T f⊆T.erase u := by
        intro v hv;exact mem_erase.mpr ⟨fun e => bad (e ▸ hv),sub hv⟩
      have tot := sum_le_sum_of_subset_of_nonneg (f:=fun v => (f v).factorization p) smaller (by intros;omega)
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ pp]

#print axioms product_dvd_lcm_mul
#print axioms exceptional_product_dvd
end
end Arxiv.«2211.10788».WindowRank
