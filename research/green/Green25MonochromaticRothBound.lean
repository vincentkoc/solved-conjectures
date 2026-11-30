import Green25MissingDoubles
import FormalConjectures.ErdosProblems.«3»
import FormalConjectures.GreensOpenProblems.«25»

/-! # The interval Roth bound for the restricted-sum partition problem -/

open Finset Filter Asymptotics
open scoped Classical Topology

namespace Green25MonochromaticRothBound

theorem interval (N : ℕ) : addRothNumber (Icc 1 N) ≤ Erdos3.r 3 N := by
  obtain ⟨S,hS,hcard,hfree⟩ := addRothNumber_spec (Icc 1 N)
  rw [← hcard]
  apply le_csSup (s := {card A | (A : Finset ℕ) (_ : A ⊆ Icc 1 N)
    (_ : (A : Set ℕ).IsAPOfLengthFree (3 : ℕ∞))})
  · refine ⟨N, ?_⟩
    rintro _ ⟨A,hA,_,rfl⟩
    simpa using card_le_card hA
  · refine ⟨S,hS,?_ ,rfl⟩
    intro T hT hAP
    obtain ⟨a,d,hsize,heq⟩ := hAP
    have terms (i : ℕ) (hi : i < 3) : a+i*d ∈ S := by
      apply hT
      rw [heq]
      exact ⟨i,by exact_mod_cast hi, by simp⟩
    have h0 : a ∈ S := by simpa using terms 0 (by decide)
    have h1 : a+d ∈ S := by simpa using terms 1 (by decide)
    have h2 := terms 2 (by decide)
    have same := hfree h0 h1 h2 (by omega)
    have hd : d = 0 := by omega
    subst d
    have hsingle : T = {a} := by
      rw [heq]
      ext x
      constructor
      · rintro ⟨i,_,rfl⟩
        simp
      · rintro rfl
        exact ⟨0,by norm_num,by simp⟩
    rw [hsingle] at hsize
    simp at hsize

theorem missing {N : ℕ} (P : Finpartition (Icc 1 N)) :
    #(Green25MissingDoubles.missing (Icc 1 N) (P.parts.biUnion restrictedSumset)) ≤
      #P.parts * Erdos3.r 3 N :=
  (Green25MissingDoubles.missing_le P _ Subset.rfl).trans
    (Nat.mul_le_mul_left _ (interval N))

theorem represented {N : ℕ} (P : Finpartition (Icc 1 N)) :
    N ≤ #(P.parts.biUnion restrictedSumset) + #P.parts * Erdos3.r 3 N := by
  have h := Green25MissingDoubles.represented P _ Subset.rfl
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact h.trans (Nat.add_le_add (card_le_card inter_subset_right)
    (Nat.mul_le_mul_left _ (interval N)))

theorem criterion {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (h : 10 * (k * Erdos3.r 3 N) ≤ 9 * N) : Green25.Property25 k N := by
  refine ⟨hk,hkN,?_⟩
  intro P hP
  have h' := represented P
  rw [hP] at h'
  omega

theorem eventual {k : ℕ → ℕ} (hrange : ∀ᶠ N in atTop, 1 ≤ k N ∧ k N ≤ N)
    (h : (fun N => (k N : ℝ) * (Erdos3.r 3 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ))) :
    ∀ᶠ N in atTop, Green25.Property25 (k N) N := by
  filter_upwards [hrange, h.bound (show (0:ℝ) < 9/10 by norm_num)] with N hk he
  apply criterion hk.1 hk.2
  change ‖(k N : ℝ) * (Erdos3.r 3 N : ℝ)‖ ≤ 9/10 * ‖(N : ℝ)‖ at he
  rw [Real.norm_of_nonneg (show 0 ≤ (k N : ℝ) * (Erdos3.r 3 N : ℝ) by positivity),
    Real.norm_of_nonneg (Nat.cast_nonneg N)] at he
  exact_mod_cast (show (10:ℝ) * ((k N:ℝ) * (Erdos3.r 3 N:ℝ)) ≤ 9 * N by linarith)

end Green25MonochromaticRothBound

#print axioms Green25MonochromaticRothBound.interval
#print axioms Green25MonochromaticRothBound.missing
#print axioms Green25MonochromaticRothBound.represented
#print axioms Green25MonochromaticRothBound.criterion
#print axioms Green25MonochromaticRothBound.eventual
