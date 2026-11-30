import Green53SpanningSyndromeRadius

/-! # Shortest words in a spanning quotient alphabet -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianQuotientThreshold
namespace Green53SectionMaskCodimension
open scoped Classical
local notation "F" => ZMod 2
variable {W : Type*} [Fintype W] [AddCommGroup W] [Module F W] [DecidableEq W]

def shortest_word {s : ℕ} (A : Finset W) (v : Fin s→W) : Prop :=
  (∀ j,v j∈A) ∧ ∀ m< s,∑ j,v j∉m • A

theorem spanning_words (A : Finset W) (full : Submodule.span F (A : Set W)=⊤) (x : W) :
    ∃ m : ℕ,x∈m • A := by
  have inspan : x∈Submodule.span F (A : Set W) := by rw [full]; trivial
  induction inspan using Submodule.span_induction with
  | mem z hz => exact ⟨1,by simpa using hz⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := jh
    exact ⟨m+n,by rw [add_nsmul]; exact add_mem_add hm hn⟩
  | smul a x hx ih =>
    rcases (show ∀ b:F,b=0 ∨ b=1 from by decide) a with h|h
    · exact ⟨0,by simp [h]⟩
    · simpa [h] using ih

theorem exact_length {r : ℕ} (A : Finset W) (zero : 0∈A) (full : Submodule.span F (A : Set W)=⊤)
    {w : W} (no : w∉r • A) : ∃ v : Fin (r+1)→W,shortest_word A v := by
  have grow : ¬((r+1) • A⊆r • A) := by
    intro stab
    have stable (j : ℕ) : (r+j) • A ⊆ r • A := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.add_succ,succ_nsmul]
        exact (show (r+j) • A+A⊆r • A+A from add_subset_add_right ih).trans (by simpa only [succ_nsmul] using stab)
    obtain ⟨m,hm⟩ := spanning_words A full w
    rcases le_total m r with le|le
    · exact no (nsmul_subset_nsmul_right zero le hm)
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
      exact no (stable j hm)
  obtain ⟨y,hy,miss⟩ := not_subset.mp grow
  obtain ⟨u,hu⟩ := mem_nsmul.mp hy
  let v (i : Fin (r+1)) := (u i).val
  have eqn : ∑ i,v i=y := by simpa only [List.sum_ofFn] using hu
  refine ⟨v,fun j => (u j).property,?_⟩
  intro m lt hm
  exact miss (eqn ▸ nsmul_subset_nsmul_right zero (by omega : m≤r) hm)

theorem finite_sum_word {I : Type*} [DecidableEq I] (U : Finset I) {v : I→W} {A : Finset W}
    (hv : ∀ j∈U,v j∈A) : ∑ j∈U,v j∈U.card • A := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [sum_insert ha,card_insert_of_notMem ha,succ_nsmul]
    simpa [add_comm] using add_mem_add (hv a (mem_insert_self ..)) (ih fun j hj => hv j (mem_insert_of_mem hj))

end Green53SectionMaskCodimension

#print axioms Green53SectionMaskCodimension.shortest_word
#print axioms Green53SectionMaskCodimension.spanning_words
#print axioms Green53SectionMaskCodimension.exact_length
#print axioms Green53SectionMaskCodimension.finite_sum_word
