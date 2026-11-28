import CunninghamSelbergSieve

/-! Uniform Selberg bound for a gap between two members of any finite set of primes. -/
namespace CunninghamChain.PopularGaps
open Finset Real

def starts (A : Finset ℕ) (g : ℕ) := A.filter (fun n => n+g∈A)

def exceptional (z g : ℕ) := z.primesLE.filter fun q => q≤4 ∨ q∣g

private lemma prime_avoids {n q : ℕ} (hn : n.Prime) (hq : q.Prime) (lt : q<n) :
    (n : ZMod q) ≠ 0 := by
  intro eq
  have d := (ZMod.natCast_eq_zero_iff n q).mp eq
  exact lt.ne ((Nat.prime_dvd_prime_iff_eq hq hn).mp d)

/-- Both forbidden residues are distinct unless the sieve prime divides the gap.
The estimate is simultaneous in the seed set and the positive gap. -/
theorem prime_gap_bound {A : Finset ℕ} {g z N : ℕ} (inside : A⊆N.primesLE)
    (gp : 0<g) (hz : 4≤z) (cut : (z^8)^4≤N) :
    ((starts A g).card:ℝ)*(log ((z:ℝ)+1))^2 ≤
      (z+1:ℕ)*(log ((z:ℝ)+1))^2+
        6*(∏ q∈exceptional z g,(1-1/(q:ℝ))⁻¹)^2*N := by
  classical
  let E := exceptional z g
  let R (q : ℕ) : Finset (ZMod q) := {0,-(g:ZMod q)}
  let T := (starts A g).filter (z<·)
  have reg {q : ℕ} (mem : q∈z.primesLE\E) : q.Prime ∧ 4<q ∧ ¬q∣g := by
    obtain ⟨hq,out⟩ := mem_sdiff.mp mem
    have no : ¬(q≤4 ∨ q∣g) := fun h => out (mem_filter.mpr ⟨hq,h⟩)
    exact ⟨Nat.prime_of_mem_primesLE hq,by omega,fun d => no (Or.inr d)⟩
  have bnd := finite_residue_sieve_bound E R T (k:=2) (by decide) (by omega : 1<z)
    (filter_subset ..) (fun q hq => by
      obtain ⟨_,big,nd⟩ := reg hq
      have ne := (ZMod.natCast_eq_zero_iff g q).not.mpr nd
      exact ⟨big,by simp [R,ne]⟩) (N:=N) (by
      intro n mem
      obtain ⟨_,ng⟩ := mem_filter.mp (mem_filter.mp mem).1
      have bound := Nat.le_of_mem_primesLE (inside ng)
      exact mem_range.mpr (by omega)) (by
      intro n hn q hq bad
      obtain ⟨a,large⟩ := mem_filter.mp hn
      obtain ⟨seed,next⟩ := mem_filter.mp a
      have lt := (Nat.le_of_mem_primesLE (mem_sdiff.mp hq).1).trans_lt large
      have pr := (reg hq).1
      have no := prime_avoids (Nat.prime_of_mem_primesLE (inside seed)) pr lt
      have after := prime_avoids (Nat.prime_of_mem_primesLE (inside next)) pr (lt.trans_le (Nat.le_add_right ..))
      simp only [R,mem_insert,mem_singleton] at bad
      rcases bad with zero|shift
      · exact no zero
      · apply after
        rw [Nat.cast_add,shift,neg_add_cancel]) cut
  have cover : starts A g ⊆ range (z+1) ∪ T := by
    intro n hn
    by_cases big : z<n
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,big⟩)
    · exact mem_union_left _ (mem_range.mpr (by omega))
  have c := (card_le_card cover).trans (card_union_le ..)
  rw [card_range] at c
  have cr : ((starts A g).card:ℝ) ≤ (z+1:ℕ)+(T.card:ℝ) := by exact_mod_cast c
  exact (mul_le_mul_of_nonneg_right cr (sq_nonneg _)).trans (by rw [add_mul];exact add_le_add le_rfl bnd)

#print axioms prime_gap_bound
end CunninghamChain.PopularGaps
