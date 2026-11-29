import Green51SymmetricDifferenceCompression

/-! # Shattered supports after coordinate compression -/

open Finset
open scoped FinsetFamily symmDiff
namespace Green51Shattering
variable {ι : Type*} [DecidableEq ι]

private def closedAt (D : Finset (Finset ι)) (b : ι) : Prop :=
  ∀ s ∈ D, s.erase b ∈ D

private theorem closed_compress {D : Finset (Finset ι)} {a b : ι}
    (old : closedAt D b) : closedAt (𝓓 a D) b := by
  intro s hs
  by_cases eq : b = a
  · subst b; exact Down.erase_mem_compression_of_mem_compression hs
  have swap : s.erase b ∆ {a} = (s ∆ {a}).erase b := by
    ext i; simp only [Finset.mem_symmDiff, mem_singleton, mem_erase]; grind
  rw [compressed_fiber] at hs ⊢
  by_cases ha : a ∈ s
  · rw [if_pos ha] at hs
    rw [if_pos (mem_erase.mpr ⟨Ne.symm eq, ha⟩), swap]
    exact ⟨old _ hs.1, old _ hs.2⟩
  · rw [if_neg ha] at hs
    rw [if_neg (fun h => ha (mem_of_mem_erase h)), swap]
    exact hs.imp (old _) (old _)

private theorem compression_mono (a : ι) {C D : Finset (Finset ι)} (sub : C ⊆ D) :
    𝓓 a C ⊆ 𝓓 a D := by
  intro s h
  rw [compressed_fiber] at h ⊢
  split at h <;> rename_i ha
  · rw [if_pos ha]; exact ⟨sub h.1, sub h.2⟩
  · rw [if_neg ha]; exact h.imp (fun h => sub h) (fun h => sub h)

private theorem compress_sums (A : Finset (Finset ι)) (T : Finset ι) :
    ∃ B D : Finset (Finset ι), B.card = A.card ∧ sums B B ⊆ D ∧
      D.shatterer ⊆ (sums A A).shatterer ∧ ∀ b ∈ T, closedAt D b := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨A, sums A A, rfl, Subset.rfl, Subset.rfl, by simp⟩
  | @insert a T _ ih =>
    obtain ⟨B, D, card, sub, sh, closed⟩ := ih
    refine ⟨𝓓 a B, 𝓓 a D, (Down.card_compression a B).trans card,
      (sums_compress a B B).trans (compression_mono a sub),
      (shatterer_compress_subset_shatterer a D).trans sh, ?_⟩
    intro b hb
    rcases mem_insert.mp hb with rfl|h
    · exact fun _ hs => Down.erase_mem_compression_of_mem_compression hs
    · exact closed_compress (closed b h)

/-- A family of the same size realizes every one of its pairwise Hamming distances
as the cardinality of a set shattered by the original double. -/
theorem compressed_distances [Fintype ι] (A : Finset (Finset ι)) :
    ∃ B : Finset (Finset ι), B.card = A.card ∧ ∀ x ∈ B, ∀ y ∈ B,
      (sums A A).Shatters (x ∆ y) := by
  classical
  obtain ⟨B, D, card, sub, sh, closed⟩ := compress_sums A univ
  have eraseAll (s : Finset ι) (hs : s ∈ D) (v : Finset ι) : s \ v ∈ D := by
    induction v using Finset.induction_on with
    | empty => simpa using hs
    | insert a v _ ih =>
      rw [sdiff_insert]; exact closed a (mem_univ _) _ ih
  refine ⟨B, card, ?_⟩
  intro x hx y hy
  apply mem_shatterer.mp
  apply sh
  apply mem_shatterer.mpr
  apply shatters_of_forall_subset
  intro t ht
  have h := eraseAll (x ∆ y) (sub (sum_mem hx hy)) ((x ∆ y) \ t)
  have eq : (x ∆ y) \ ((x ∆ y) \ t) = t := by
    ext i; simp only [mem_sdiff]; specialize @ht i; tauto
  rwa [eq] at h

end Green51Shattering

#print axioms Green51Shattering.compressed_distances
