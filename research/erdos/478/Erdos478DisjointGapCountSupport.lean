import Erdos478ExactRencontresFrequencies
import Erdos478DefectSumRanges
import Erdos478JointRencontresFrequencies

/-! Exact support of the sum of fixed-point counts on any retained coordinates. -/

namespace Erdos478.DiscriminantCharacters
open Finset Equiv FrobeniusCounts LowGapAction FrobeniusCertificates
open scoped Classical
noncomputable section

theorem derangements_two_pos (n : ℕ) : 0<numDerangements (n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [numDerangements_add_two]
    exact Nat.mul_pos (by omega) (Nat.add_pos_right _ ih)

theorem moved_permutation {k n : ℕ} (hk : n≤k) (hn : n≠1) :
    ∃ g : Perm (Fin k),pointCount g+n=k := by
  have pos : 0<numDerangements n := by
    rcases n with _|_|n
    · decide
    · omega
    · exact derangements_two_pos n
  have card := count_exact k (k-n) (Nat.sub_le ..)
  rw [show k-(k-n)=n by omega] at card
  have non : 0<(univ.filter fun g : Perm (Fin k) ↦ pointCount g=k-n).card :=
    card ▸ Nat.mul_pos (Nat.choose_pos (Nat.sub_le ..)) pos
  obtain ⟨g,hg⟩ := card_pos.mp non
  exact ⟨g,by have h := (mem_filter.mp hg).2; omega⟩

theorem fixed_moved_total {k : ℕ} (g : Perm (Fin k)) : pointCount g+g.support.card=k := by
  simpa [pointCount,Perm.support] using
    (card_filter_add_card_filter_not (s:=(univ : Finset (Fin k))) (fun x ↦ g x=x))

theorem fixed_sum_support (s : Finset (Fin 14)) (b : ℕ) :
    (∃ π : RootPermutations, (∑ i∈s,pointCount (π i))=b) ↔
      b≤∑ i∈s,lengthAt i ∧ (∑ i∈s,lengthAt i)-b≠1 := by
  constructor
  · rintro ⟨π,rfl⟩
    have sumEq : (∑ i∈s,pointCount (π i))+(∑ i∈s,(π i).support.card)=∑ i∈s,lengthAt i := by
      rw [←sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ fixed_moved_total (π i)
    have skip := displacement_sum_ne_one s (fun i ↦ (π i).support.card) (fun i _ ↦ (π i).card_support_ne_one)
    omega
  · rintro ⟨le,ne⟩
    obtain ⟨f,hf,tot⟩ := distribute_displacement lengthAt
      (fun i ↦ (by decide : 3≤23).trans (length_conditions i).2.1) s
      ((∑ i∈s,lengthAt i)-b) (Nat.sub_le ..) ne
    have each (i : Fin 14) : ∃ g : Perm (Fin (lengthAt i)), i∈s → pointCount g+f i=lengthAt i := by
      by_cases hi : i∈s
      · obtain ⟨g,hg⟩ := moved_permutation (hf i hi).1 (hf i hi).2
        exact ⟨g,fun _ ↦ hg⟩
      · exact ⟨1,fun h ↦ (hi h).elim⟩
    choose π hπ using each
    refine ⟨π,?_⟩
    have sumEq : (∑ i∈s,pointCount (π i))+(∑ i∈s,f i)=∑ i∈s,lengthAt i := by
      rw [←sum_add_distrib]
      exact sum_congr rfl hπ
    omega

theorem joint_mean_pos (E : (Fin 14 → ℕ) → Prop) :
    0<jointMean E ↔ ∃ π : RootPermutations, E (fun i ↦ pointCount (π i)) := by
  simp only [jointMean,uniform,LinearMap.coe_mk,AddHom.coe_mk,sum_boole,
    div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Fintype.card_pos (α:=RootPermutations))),
    Nat.cast_pos,card_pos,Finset.Nonempty,mem_filter,mem_univ,true_and]

theorem retained_mass_pos (s : Finset (Fin 14)) (b : ℕ) :
    0<jointMean (fun u ↦ (∑ i∈s,u i)=b) ↔
      b≤∑ i∈s,lengthAt i ∧ (∑ i∈s,lengthAt i)-b≠1 :=
  (joint_mean_pos _).trans (fixed_sum_support s b)

#print axioms derangements_two_pos
#print axioms moved_permutation
#print axioms fixed_moved_total
#print axioms fixed_sum_support
#print axioms joint_mean_pos
#print axioms retained_mass_pos
end
end Erdos478.DiscriminantCharacters
