import GowersLongFiniteRealization

/-! # Passing a bound for finite ordered alphabets back to the original supremum -/

namespace Arxiv.«1609.08688».TypeClasses

theorem original_of_ordered_bound
    (h : ∀ {m n : ℕ} (t : Fin m → Fin 3 → Fin n), (∀ a b, a < b → lt₂ (t a) (t b)) →
      (m:ℝ) ≤ Real.sqrt n ^ 3) : (type_of% Arxiv.«1609.08688».maximalLength_le_strong) := by
  intro n
  have B : 0 ≤ Real.sqrt (n:ℝ)^3 := by positivity
  suffices bound : maximalLength n ≤ ⌊Real.sqrt (n:ℝ)^3⌋₊ by
    exact (show (maximalLength n:ℝ) ≤ (⌊Real.sqrt (n:ℝ)^3⌋₊:ℝ) by exact_mod_cast bound).trans
      (Nat.floor_le B)
  apply csSup_le
  · exact ⟨0,⟨[],by simp,isIncreasing₂_nil,rfl⟩⟩
  · rintro _ ⟨s,hs,hp,rfl⟩
    have hr (i : Fin s.length) (j : Fin 3) : 1 ≤ s[i] j ∧ s[i] j ≤ n :=
      hs _ (List.getElem_mem i.isLt) ⟨j,rfl⟩
    let t (i : Fin s.length) (j : Fin 3) : Fin n :=
      ⟨s[i] j - 1, by have := hr i j; omega⟩
    apply Nat.le_floor
    apply h t
    intro a b hab
    obtain ⟨i,j,hij,hi,hj⟩ := List.pairwise_iff_get.mp hp a b hab
    refine ⟨i,j,hij,?_,?_⟩
    · change s[a] i - 1 < s[b] i - 1
      change s[a] i < s[b] i at hi
      have := hr a i
      omega
    · change s[a] j - 1 < s[b] j - 1
      change s[a] j < s[b] j at hj
      have := hr a j
      omega

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.original_of_ordered_bound
