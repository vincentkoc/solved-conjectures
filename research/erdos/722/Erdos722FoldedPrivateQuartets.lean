import Erdos722FoldedExactIntersectionProfile

/-! Blocks belonging to only one member of the folded cover. -/

namespace Erdos722.FoldedSystems
open Finset OnePoint
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

def exclusive (t : OnePoint K) (B : Finset K) : Prop :=
  B ∈ row t ∧ ∀ s : OnePoint K,B ∈ row s → s=t

/-- An exclusively covered quartet in a finite row cannot contain its pole. -/
theorem exclusive_omits {t : K} {B : Finset K} (h : exclusive (↑t) B) : t∉B := by
  obtain ⟨s,hs,_⟩ := unique_external B ((mem_row _ _).mp h.1).1
  have eq := h.2 s hs.2
  subst s
  exact fun ht ↦ hs.1 ((mem_finiteLabel B t).mpr ht)

theorem overlap_upper {s t : OnePoint K} (h : s≠t) :
    3*overlap s t ≤ Fintype.card K-1 := by
  cases s with
  | infty =>
    cases t with
    | infty => exact (h rfl).elim
    | coe t => rw [affine_pair_profile]; split_ifs <;> omega
  | coe s =>
    cases t with
    | infty =>
      have sym : overlap (↑s : OnePoint K) ∞ = overlap (∞ : OnePoint K) (↑s) := by
        unfold overlap
        rw [inter_comm]
      rw [sym,affine_pair_profile]
      split_ifs <;> omega
    | coe t =>
      rw [finite_pair_profile (fun e ↦ h (congrArg OnePoint.some e))]
      split_ifs <;> omega

theorem exclusive_exists (t : OnePoint K) (hq : 11 ≤ Fintype.card K) :
    ∃ B : Finset K,exclusive t B := by
  classical
  by_contra! none
  let others := (univ : Finset (OnePoint K)).erase t
  have covered : row t ⊆ others.biUnion (fun s ↦ row t ∩ row s) := by
    intro B hB
    have other : ∃ s : OnePoint K,B∈row s ∧ s≠t := by
      by_contra! lone
      exact none B ⟨hB,lone⟩
    obtain ⟨s,hs,hst⟩ := other
    exact mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨hst,mem_univ _⟩,mem_inter.mpr ⟨hB,hs⟩⟩
  have projective : Fintype.card (OnePoint K)=Fintype.card K+1 :=
    (Fintype.card_congr (Equiv.refl (Option K))).trans (Fintype.card_option (α := K))
  have qcard : others.card=Fintype.card K := by simp [others,projective]
  have small : 3*(row t).card ≤ Fintype.card K*(Fintype.card K-1) := calc
    _ ≤ 3*∑ s∈others,overlap t s :=
      Nat.mul_le_mul_left _ ((card_le_card covered).trans (card_biUnion_le ..))
    _ = ∑ s∈others,3*overlap t s := by rw [mul_sum]
    _ ≤ ∑ _∈others,(Fintype.card K-1) := sum_le_sum fun s hs ↦ overlap_upper (mem_erase.mp hs).1.symm
    _ = _ := by simp [qcard]
  have hrow := row_size t
  have he := Nat.descFactorial_eq_factorial_mul_choose (Fintype.card K) 3
  norm_num [Nat.factorial,Nat.descFactorial,←hrow] at he
  have big := Nat.mul_lt_mul_of_pos_left (show 8<Fintype.card K-2 by omega)
    (show 0<Fintype.card K*(Fintype.card K-1) by exact Nat.mul_pos (by omega) (by omega))
  nlinarith only [big,small,he]

#print axioms exclusive_omits
#print axioms overlap_upper
#print axioms exclusive_exists
end Erdos722.FoldedSystems
