import CunninghamGrowingPrimeChoices
import Mathlib.Data.Nat.ChineseRemainder

/-! Primes that can force a zero of one affine form while keeping a fixed
family nonzero. The number excluded is controlled by the integer resultants. -/
namespace CunninghamChain.AffineMask
open Finset

def bad {k : ℕ} (a c : Fin k → ℕ) (s t : ℕ) : Finset ℕ :=
  s.primeFactors ∪ univ.biUnion fun i => (Nat.dist (s*c i) (a i*t)).primeFactors

theorem bad_card {k s t L : ℕ} (a c : Fin k → ℕ) (sp : 0<s) (size : s≤2^L)
    (rows : ∀ i, s*c i≤2^L ∧ a i*t≤2^L ∧ s*c i≠a i*t) :
    (bad a c s t).card≤(k+1)*L := by
  have each (i : Fin k) : (Nat.dist (s*c i) (a i*t)).primeFactors.card≤L := by
    obtain ⟨l,r,ne⟩ := rows i
    apply GrowingDepth.divisor_budget (Nat.dist_pos_of_ne ne)
    rcases le_total (s*c i) (a i*t) with h|h
    · rw [Nat.dist_eq_sub_of_le h];omega
    · rw [Nat.dist_eq_sub_of_le_right h];omega
  unfold bad
  apply (card_union_le ..).trans
  have h := card_biUnion_le_card_mul (univ : Finset (Fin k))
    (fun i => (Nat.dist (s*c i) (a i*t)).primeFactors) L (fun i _ => each i)
  rw [card_fin] at h
  have := GrowingDepth.divisor_budget sp size
  rw [Nat.add_mul,one_mul];omega

theorem root_away {k s t p : ℕ} (a c : Fin k → ℕ) (pp : p.Prime) (sp : 0<s)
    (ne : ∀ i, s*c i≠a i*t) (ok : p∉bad a c s t) :
    ∃ r : ℕ, p∣s*r+t ∧ ∀ i, ¬p∣a i*r+c i := by
  let : Fact p.Prime := ⟨pp⟩
  have sn : (s:ZMod p)≠0 := by
    intro z
    exact ok (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨pp,(ZMod.natCast_eq_zero_iff ..).mp z,sp.ne'⟩))
  obtain ⟨r,hr⟩ := ZMod.natCast_zmod_surjective (-(t:ZMod p)/(s:ZMod p))
  have hz : (s:ZMod p)*r+t=0 := by rw [hr];field_simp;ring
  refine ⟨r,(ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact hz),?_⟩
  intro i holds
  have ha := (ZMod.natCast_eq_zero_iff ..).mpr holds
  push_cast at ha
  have eq : ((s*c i:ℕ):ZMod p)=((a i*t:ℕ):ZMod p) := by
    push_cast;linear_combination (s:ZMod p)*ha-(a i:ZMod p)*hz
  have me := (ZMod.natCast_eq_natCast_iff ..).mp eq
  have divides : p∣Nat.dist (s*c i) (a i*t) := by
    rcases le_total (s*c i) (a i*t) with h|h
    · exact Nat.dist_eq_sub_of_le h ▸ (Nat.modEq_iff_dvd' h).mp me
    · exact Nat.dist_eq_sub_of_le_right h ▸ (Nat.modEq_iff_dvd' h).mp me.symm
  exact ok (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,Nat.mem_primeFactors.mpr
    ⟨pp,divides,(Nat.dist_pos_of_ne (ne i)).ne'⟩⟩))

#print axioms bad_card
#print axioms root_away
end CunninghamChain.AffineMask
