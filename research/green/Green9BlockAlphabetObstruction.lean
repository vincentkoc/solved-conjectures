import Green9SymmetricAlphabetBound

/-! # Permuting coordinates within fixed blocks -/

open Green9FourTermProgressions Green9FourSymbolPopulations Green9PermutationOrbitCubes
open Combinatorics

namespace Green9BlockAlphabetObstruction

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def Within (π : ι → κ) (A : Finset (Word ι)) : Prop :=
  ∀ x ∈ A, ∀ g : Equiv.Perm ι, (∀ i, π (g i) = π i) → x ∘ g ∈ A

omit [Fintype κ] in
theorem block_not_rich (π : ι → κ) (A : Finset (Word ι)) (hA : (A : Set (Word ι)).IsAPOfLengthFree 4)
    (hs : Within π A) {x} (hx : x ∈ A) (j : κ) :
    ¬rich 1 (fun i : {i : ι // π i = j} ↦ x i) := by
  classical
  intro h
  obtain ⟨b, e, he⟩ := alignment h
  let f := e.trans (Function.Embedding.subtype (fun i : ι ↦ π i = j))
  have hf : Aligned x f b := he
  let L : Line (Fin 4) (Fin 1) := ⟨fun _ ↦ none, ⟨0, rfl⟩⟩
  apply pullback_line_free hf hA L
  intro t
  apply hs x hx ((turn (L t)).viaFintypeEmbedding f)
  intro i
  by_cases hI : i ∈ Set.range f
  · obtain ⟨u, rfl⟩ := hI
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
    exact (e ((turn (L t)) u)).property.trans (e u).property.symm
  · simp [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range, hI]

omit [Fintype κ] in
theorem block_alphabets (π : ι → κ) (A : Finset (Word ι)) (hA : (A : Set (Word ι)).IsAPOfLengthFree 4)
    (hs : Within π A) {x} (hx : x ∈ A) :
    ∃ B : κ → Finset (ZMod 5), (∀ j, (B j).card = 3) ∧ ∀ i, x i ∈ B (π i) := by
  classical
  have localB (j : κ) : ∃ B : Finset (ZMod 5), B.card = 3 ∧ ∀ i : {i // π i = j}, x i ∈ B := by
    let w (i : {i // π i = j}) := x i
    obtain ⟨a, b, hab, ha, hb⟩ := two_rare (block_not_rich π A hA hs hx j)
    have miss (t : ZMod 5) (ht : freq w t < 1) (i : {i // π i = j}) : w i ≠ t := by
      intro hi
      have hh : i ∈ Finset.univ.filter (fun i ↦ w i = t) := by simp [hi]
      exact (Nat.not_lt_of_ge (Finset.card_pos.mpr ⟨i, hh⟩)) ht
    refine ⟨Finset.univ \ {a, b}, ?_, fun i ↦ ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hab]
      decide
    · change w i ∈ _
      simp [miss a ha i, miss b hb i]
  choose B hc hm using localB
  exact ⟨B, hc, fun i ↦ hm (π i) ⟨i, rfl⟩⟩

theorem block_bound (π : ι → κ) (A : Finset (Word ι)) (hA : (A : Set (Word ι)).IsAPOfLengthFree 4)
    (hs : Within π A) : A.card ≤ 10^(Fintype.card κ) * 3^(Fintype.card ι) := by
  classical
  let T := (Finset.univ : Finset (ZMod 5)).powersetCard 3
  let U := Fintype.piFinset (fun _ : κ ↦ T)
  let words (B : κ → Finset (ZMod 5)) := Fintype.piFinset (fun i ↦ B (π i))
  have he : A ⊆ U.biUnion words := by
    intro x hx
    obtain ⟨B, hB, hm⟩ := block_alphabets π A hA hs hx
    apply Finset.mem_biUnion.mpr
    refine ⟨B, Fintype.mem_piFinset.mpr (fun j ↦ ?_), Fintype.mem_piFinset.mpr hm⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB j⟩
  calc
    _ ≤ _ := Finset.card_le_card he
    _ ≤ ∑ B ∈ U, (words B).card := Finset.card_biUnion_le
    _ = ∑ _ ∈ U, 3^(Fintype.card ι) := by
      apply Finset.sum_congr rfl
      intro B hB
      have hc (i : ι) : (B (π i)).card = 3 :=
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hB (π i))).2
      simp [words, Fintype.card_piFinset, hc]
    _ = _ := by simp [U, T, Fintype.card_piFinset]; norm_num [Nat.choose]

end Green9BlockAlphabetObstruction
