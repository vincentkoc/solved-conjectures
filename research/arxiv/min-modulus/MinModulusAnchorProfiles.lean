import MinModulusIndexedProfiles
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-! # Anchored multiplicity profiles and their forbidden residues -/

open Finset
namespace Arxiv.«2607.08366».RandomValidity

noncomputable def profiles (k t : ℕ) := (univ : Finset (Fin k)).finsuppAntidiag t

theorem profile_count (k t : ℕ) : (profiles k t).card = (k+t-1).choose t := by
  simp [profiles,card_finsuppAntidiag_nat_eq_choose]

theorem mem_profiles {k t : ℕ} {m : Fin k →₀ ℕ} : m ∈ profiles k t ↔ ∑ i, m i=t := by
  simp [profiles]

theorem entry_bound {k t : ℕ} {m : Fin k →₀ ℕ} (hm : m ∈ profiles k t) (i : Fin k) :
    m i ≤ t := by
  rw [←mem_profiles.mp hm]
  exact single_le_sum (fun j _ => Nat.zero_le (m j)) (mem_univ i)

def predicted {k p : ℕ} (m : Fin k →₀ ℕ) (x : Fin k → ZMod p) :=
  ∑ i, ((m i:ZMod p)-1)*x i

theorem forbid_anchor {k p : ℕ} (x : Fin k → ZMod p) {m : Fin k →₀ ℕ}
    (hm : m ∈ profiles k (k+1)) :
    ¬indexedValid (Fin.cons (predicted m x) x) := by
  apply invalid_of_profile (m:=Fin.cons 0 (fun i => m i))
  · rw [Fin.sum_univ_succ]
    simpa using mem_profiles.mp hm
  · exact ⟨0,by simp⟩
  · rw [Fin.sum_univ_succ]
    simp [predicted]

theorem predicted_sub {k p : ℕ} (m l : Fin k →₀ ℕ) (x : Fin k → ZMod p) :
    predicted m x - predicted l x = ∑ i, ((m i:ZMod p)-(l i:ZMod p))*x i := by
  unfold predicted
  rw [←sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by ring)

theorem coefficient_diff {k t p : ℕ} (ht : t < p) {m l : Fin k →₀ ℕ}
    (hm : m ∈ profiles k t) (hl : l ∈ profiles k t) (hne : m ≠ l) :
    ∃ i, (m i:ZMod p)-(l i:ZMod p) ≠ 0 := by
  by_contra! h
  apply hne
  ext i
  have he := (ZMod.natCast_eq_natCast_iff ..).mp (sub_eq_zero.mp (h i))
  change m i % p = l i % p at he
  simpa only [Nat.mod_eq_of_lt ((entry_bound hm i).trans_lt ht),Nat.mod_eq_of_lt ((entry_bound hl i).trans_lt ht)] using he

end Arxiv.«2607.08366».RandomValidity

#print axioms Arxiv.«2607.08366».RandomValidity.profile_count
#print axioms Arxiv.«2607.08366».RandomValidity.mem_profiles
#print axioms Arxiv.«2607.08366».RandomValidity.entry_bound
#print axioms Arxiv.«2607.08366».RandomValidity.forbid_anchor
#print axioms Arxiv.«2607.08366».RandomValidity.predicted_sub
#print axioms Arxiv.«2607.08366».RandomValidity.coefficient_diff
