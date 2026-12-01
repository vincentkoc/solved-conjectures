import Erdos44TranslatedBlockCollisions

/-! To realize a missing positive difference, adjoin one far-away pair.
This is the difference-filling step of Cilleruelo and Nathanson. -/

open Finset Erdos44ShortDifferencePruning Erdos44TranslatedBlockCollisions

namespace Erdos44PrescribedDifferences

theorem fill {N d : ℕ} (A : Finset ℕ) (sa : IsSidon (A:Set ℕ)) (old : ∀ a∈A,a ≤ N)
    (hd : 0<d) : ∃ (M : ℕ) (B : Finset ℕ), N ≤ M ∧ B⊆Ioc N M ∧
      IsSidon (↑(A∪B):Set ℕ) ∧ ∃ a∈A∪B,a+d∈A∪B := by
  by_cases found : ∃ a∈A,a+d∈A
  · exact ⟨N,∅,le_rfl,empty_subset _,by simpa using sa,by simpa using found⟩
  let S : Finset ℕ := {0,d}
  let T := 2*N+d+1
  have forbid {a b : ℕ} (ha : a∈A) (hb : b∈A) : a+d≠b := fun eq => found ⟨a,ha,eq ▸ hb⟩
  have sid : IsSidon (S:Set ℕ) := by
    intro a ha b hb c hc e he sum
    change a∈S at ha
    change b∈S at hb
    change c∈S at hc
    change e∈S at he
    simp only [S,mem_insert,mem_singleton] at ha hb hc he
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      rcases hc with rfl|rfl <;> rcases he with rfl|rfl <;> omega
  have intact : keep A S T=S := by
    ext x
    constructor
    · exact fun h => (mem_sdiff.mp h).1
    · intro hx
      apply mem_sdiff.mpr ⟨hx,?_⟩
      intro bad
      rcases mem_union.mp bad with hb|hb
      · obtain ⟨⟨y,z⟩,hp,_⟩ := mem_image.mp hb
        obtain ⟨hp,ha⟩ := mem_filter.mp hp
        obtain ⟨hy,hz,neq⟩ := mem_offDiag.mp hp
        obtain ⟨a,ha,b,hb,eq⟩ := ha
        change a+y=b+z at eq
        have ab := forbid ha hb
        have ba := forbid hb ha
        change y∈S at hy
        change z∈S at hz
        change y≠z at neq
        simp only [S,mem_insert,mem_singleton] at hy hz
        omega
      · obtain ⟨a,ha,y,_,z,_,eq⟩ := (mem_filter.mp hb).2
        have ub := old a ha
        simp only [S,mem_insert,mem_singleton] at hx
        dsimp [T] at eq
        omega
  have res := block_sidon (S:=S) old (show 2*N<T by dsimp [T];omega) sa sid
  rw [intact] at res
  have p0 : T∈shift T S := mem_image.mpr ⟨0,by simp [S],by simp⟩
  have pd : T+d∈shift T S := mem_image.mpr ⟨d,by simp [S],rfl⟩
  refine ⟨T+d,shift T S,by dsimp [T];omega,?_,res,T,mem_union_right _ p0,mem_union_right _ pd⟩
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  simp only [S,mem_insert,mem_singleton] at hx
  apply mem_Ioc.mpr
  dsimp [T]
  omega

end Erdos44PrescribedDifferences
