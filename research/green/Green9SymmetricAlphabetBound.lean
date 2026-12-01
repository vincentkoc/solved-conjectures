import Green9RareSymbolCover
import Green9AveragePermutationOverlap

/-! # Sharp exponential base for four-term AP-free permutation-invariant sets -/

open Green9FourTermProgressions Green9PermutationOrbitCubes Green9FourSymbolPopulations
open Green9AveragePermutationOverlap Combinatorics
open scoped Classical

namespace Green9SymmetricAlphabetBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Symmetric (A : Finset (Word ι)) := ∀ x ∈ A, ∀ g : Equiv.Perm ι, x ∘ g ∈ A

theorem not_rich (A : Finset (Word ι)) (hA : (A : Set (Word ι)).IsAPOfLengthFree 4)
    (hs : Symmetric A) {x} (hx : x ∈ A) : ¬rich 1 x := by
  intro h
  obtain ⟨b, e, he⟩ := alignment h
  let L : Line (Fin 4) (Fin 1) := ⟨fun _ ↦ none, ⟨0, rfl⟩⟩
  exact pullback_line_free he hA L (fun j ↦ hs x hx ((turn (L j)).viaFintypeEmbedding e))

theorem missing_pair (A : Finset (Word ι)) (hA : (A : Set (Word ι)).IsAPOfLengthFree 4)
    (hs : Symmetric A) {x} (hx : x ∈ A) : ∃ B : Finset (ZMod 5), B.card = 3 ∧ ∀ i, x i ∈ B := by
  obtain ⟨a, b, hab, ha, hb⟩ := two_rare (not_rich A hA hs hx)
  let B : Finset (ZMod 5) := Finset.univ \ {a, b}
  have hB : B.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hab]
    decide
  have miss (t : ZMod 5) (ht : freq x t<1) (i : ι) : x i ≠ t := by
    intro hi
    have hh : i ∈ Finset.univ.filter (fun j ↦ x j = t) := by simp [hi]
    have := Finset.card_pos.mpr ⟨i, hh⟩
    change (Finset.univ.filter (fun j ↦ x j = t)).card < 1 at ht
    omega
  exact ⟨B, hB, fun i ↦ by simp [B, miss a ha i, miss b hb i]⟩

theorem upper (A : Finset (Word ι)) (hA : (A : Set (Word ι)).IsAPOfLengthFree 4)
    (hs : Symmetric A) : A.card ≤ 10 * 3^(Fintype.card ι) := by
  classical
  let T := (Finset.univ : Finset (ZMod 5)).powersetCard 3
  let words (B : Finset (ZMod 5)) := Fintype.piFinset (fun _ : ι ↦ B)
  have he : A ⊆ T.biUnion words := by
    intro x hx
    obtain ⟨B, hB, hm⟩ := missing_pair A hA hs hx
    exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB⟩,
      Fintype.mem_piFinset.mpr hm⟩
  calc
    _ ≤ _ := Finset.card_le_card he
    _ ≤ ∑ B ∈ T, (words B).card := Finset.card_biUnion_le
    _ = ∑ _ ∈ T, 3^(Fintype.card ι) := by
      apply Finset.sum_congr rfl
      intro B hB
      simp [words, Fintype.card_piFinset, (Finset.mem_powersetCard.mp hB).2]
    _ = _ := by simp [T]; norm_num [Nat.choose]

def ternary (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (Word ι) :=
  Fintype.piFinset (fun _ ↦ ({0, 1, 2} : Finset (ZMod 5)))

theorem ternary_card : (ternary ι).card = 3^(Fintype.card ι) := by
  have hc : ({0, 1, 2} : Finset (ZMod 5)).card = 3 := by decide
  simp [ternary, Fintype.card_piFinset, hc]

theorem ternary_symmetric : Symmetric (ternary ι) := by
  intro x hx g
  exact Fintype.mem_piFinset.mpr (fun i ↦ Fintype.mem_piFinset.mp hx (g i))

theorem ternary_free : ((ternary ι : Finset _) : Set (Word ι)).IsAPOfLengthFree 4 := by
  apply (free_iff _).2
  intro a d hd ht
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by by_contra! h; exact hd (funext h)
  have line : ∀ aux diff : ZMod 5, diff ≠ 0 →
      ¬∀ j : Fin 4, aux + j.val • diff ∈ ({0, 1, 2} : Finset (ZMod 5)) := by decide +kernel
  exact line (a i) (d i) hi (fun j ↦ Fintype.mem_piFinset.mp (ht j) i)

theorem ternary_overlap (g : Equiv.Perm ι) : overlap (ternary ι) g = (ternary ι).card := by
  unfold overlap
  rw [Finset.filter_true_of_mem (fun x hx ↦ ternary_symmetric x hx g)]

end Green9SymmetricAlphabetBound
