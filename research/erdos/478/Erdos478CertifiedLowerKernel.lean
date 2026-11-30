import Erdos478CertifiedGapDerangements
import Erdos478LowerDegreeActions

/-! After observing all roots at smaller positive lengths, the relative group
at an obstructed prime still has one orbit on distinct ordered pairs. -/

namespace Erdos478.StoppedGaps
open Polynomial Equiv Finset BinaryGap FirstCollision FrobeniusCounts
noncomputable section

variable (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K]

theorem obstructed_lower_pairs (s : Finset ℕ) {l : ℕ} (hl : l.Prime) (ob : obstructed l)
    (small : ∀ k ∈ s, 0 < k ∧ k < l)
    (split : ∀ k ∈ insert l s, ((rationalGap k).map (algebraMap ℚ K)).Splits)
    (a b c d : GapRoots K l) (pat : a=b ↔ c=d) :
    ∃ n : LowerKernel K s, n.val • a=c ∧ n.val • b=d := by
  classical
  by_cases hab : a=b
  · subst b
    obtain rfl := pat.mp rfl
    obtain ⟨n,hn⟩ := lower_transitive K s hl small split a c
    exact ⟨n,hn,hn⟩
  let : Fact l.Prime := ⟨hl⟩
  let F := rationalGap l
  let : Fact ((F.map (algebraMap ℚ K)).Splits) := ⟨split _ (mem_insert_self ..)⟩
  let ρ := Gal.galActionHom F K
  let π := Gal.restrict F K
  have hB : ¬l ∣ Nat.card ((i : s) → Perm (GapRoots K i.val)) := by
    rw [Nat.card_pi]
    apply hl.prime.not_dvd_finsetProd
    intro i _
    rw [Nat.card_perm,Nat.card_eq_fintype_card,gap_card_of_pos K (small i i.prop).1
      (split i (mem_insert_of_mem i.prop)),hl.dvd_factorial]
    exact (small i i.prop).2.not_ge
  have size : Fintype.card (F.rootSet K)=l := gap_card K hl (split _ (mem_insert_self ..))
  have irr : Irreducible F := GapFamilies.irreducible_gap_rat hl.pos
  have deg : F.natDegree=l := (card_rootSet_eq_natDegree irr.separable
    (split l (mem_insert_self ..))).symm.trans size
  have hd : l ∣ Nat.card F.Gal := deg ▸ Gal.prime_degree_dvd_card irr (deg ▸ hl)
  obtain ⟨σ,derange,power⟩ := ob
  let e := Gal.rootsEquivRoots F K
  have fixed (x : F.rootSet K) : ρ σ x ≠ x := by
    intro eq
    have transported : e (σ • e.symm x) = x := eq
    exact derange (e.symm x) (congrArg Subtype.val (e.injective
      (transported.trans (e.apply_symm_apply x).symm)))
  have faithful := Gal.galActionHom_injective F K
  obtain ⟨g,hg,ha,hb⟩ := PrimeDifferences.kernel_pair_transitive π
    (Gal.restrict_surjective F K) (lowerAction K s) ρ faithful size hd hB
    (PrimeDifferences.nonaffine_of_derangement ρ faithful fixed power) hab
    (fun h => hab (pat.mpr h))
  exact ⟨⟨g,hg⟩,
    Subtype.ext ((Gal.galActionHom_restrict F K g a).symm.trans (congrArg Subtype.val ha)),
    Subtype.ext ((Gal.galActionHom_restrict F K g b).symm.trans (congrArg Subtype.val hb))⟩

#print axioms obstructed_lower_pairs
end
end Erdos478.StoppedGaps
