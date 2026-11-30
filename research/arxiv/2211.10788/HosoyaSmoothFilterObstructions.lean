import HosoyaFilteredPrimeRecurrence

/-! Exact obstructions to simultaneous recurrence over all filters of smooth period. -/
namespace Arxiv.«2211.10788».IsolatedPrimeDensity
open AlmostPrimeSupport
noncomputable section

def smooth (Y h : ℕ) := ∀ q∈h.primeFactors, q≤Y
def filterFailure (Y m : ℕ) := ∃ h>0, smooth Y h ∧ ∃ P : ℕ → Prop,
  periodic h P ∧ occurs P m ∧ ¬recurs P m

theorem true_recurs (m : ℕ) : recurs (fun _ => True) m ↔ Recurring m 1 := by
  simp only [recurs,Recurring,true_and,Nat.isAlmostPrime_one_iff]

theorem filterFailure_iff {m : ℕ} [NeZero m] (Y : ℕ) :
    filterFailure Y m ↔ (occurs (fun _ => True) m ∧ ¬Recurring m 1) ∨
      ∃ q≤Y, q.Prime ∧ m∣lucasFibonacciSum q := by
  constructor
  · rintro ⟨h,hp,sm,P,per,hit,iso⟩
    rcases isolated_filter_cover hp per hit iso with ex|⟨q,hq,div⟩
    · exact Or.inl ex
    · exact Or.inr ⟨q,sm q hq,Nat.prime_of_mem_primeFactors hq,div⟩
  · rintro (⟨hit,iso⟩|⟨q,le,pr,hit⟩)
    · exact ⟨1,by decide,by simp [smooth],fun _ => True,fun _ _ _ _ => trivial,
        hit,fun often => iso ((true_recurs m).mp often)⟩
    · refine ⟨q,pr.pos,?_,fun r => q∣r,?_,⟨q,pr,dvd_refl _,hit⟩,?_⟩
      · simpa [smooth,pr.primeFactors] using le
      · intro a b cls good
        exact (cls.dvd_iff (dvd_refl q)).mp good
      · intro often
        obtain ⟨r,large,rp,div,_⟩ := often q
        exact large.ne ((Nat.prime_dvd_prime_iff_eq pr rp).mp div)

#print axioms filterFailure_iff
end
end Arxiv.«2211.10788».IsolatedPrimeDensity
