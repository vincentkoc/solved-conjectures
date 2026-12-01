import CurlingPrefixDisagreement

/-! Recover the entire seed of a first prefix disagreement from its short initial period. -/

set_option pp.fullNames true

namespace Arxiv.«0912.2382».PrefixLaws

theorem seed_prefix (L : List ℤ) (j : ℕ) : L <+: S L j := by
  induction j with
  | zero => exact ⟨[],by simp [S]⟩
  | succ j ih => exact ih.trans (List.prefix_append ..)

theorem copies_prefix {Y : List ℤ} {i j : ℕ} (h : i ≤ j) :
    (List.replicate i Y).flatten <+: (List.replicate j Y).flatten := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.replicate_add,List.flatten_append]
  exact List.prefix_append ..

theorem recover_prefix {W Y : List ℤ} {r : ℕ} (hy : Y ≠ [])
    (h : W <+: (List.replicate r Y).flatten) :
    W = ((List.replicate W.length Y).flatten).take W.length := by
  have len : 1 ≤ Y.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hy)
  have le : W.length ≤ ((List.replicate W.length Y).flatten).length := by
    simpa using Nat.le_mul_of_pos_right W.length len
  have sub : W <+: (List.replicate W.length Y).flatten := by
    rcases le_total r W.length with small | big
    · exact h.trans (copies_prefix small)
    · exact List.prefix_of_prefix_length_le h (copies_prefix big) le
  obtain ⟨tail,eq⟩ := sub
  rw [←eq]
  simp

theorem compressed_seed {L : List ℤ} {a : ℤ} {T : ℕ} (non : L ≠ [])
    (short : T ≤ (a::L).length) (h : ¬agree T a L) :
    ∃ Y : List ℤ, Y ≠ [] ∧ Y <+: (a::L) ∧
      2*Y.length ≤ (a::L).length + T ∧
      (a::L) = ((List.replicate (a::L).length Y).flatten).take (a::L).length := by
  obtain ⟨j,hj,Y,r,hy,hr,power⟩ := first_disagreement non h
  have pre := seed_prefix (a::L) j
  rw [power] at pre
  have length := congrArg List.length power
  have lengths : (a::L).length + j = r*Y.length := by simpa [S_length] using length
  have size : 2*Y.length ≤ (a::L).length + T := (Nat.mul_le_mul_right _ hr).trans (by omega)
  have single : Y <+: (List.replicate r Y).flatten := by
    simpa using (copies_prefix (Y:=Y) (i:=1) (by omega : 1≤r))
  exact ⟨Y,hy,List.prefix_of_prefix_length_le single pre (by omega),size,recover_prefix hy pre⟩

#print axioms Arxiv.«0912.2382».PrefixLaws.seed_prefix
#print axioms Arxiv.«0912.2382».PrefixLaws.copies_prefix
#print axioms Arxiv.«0912.2382».PrefixLaws.recover_prefix
#print axioms Arxiv.«0912.2382».PrefixLaws.compressed_seed

end Arxiv.«0912.2382».PrefixLaws
