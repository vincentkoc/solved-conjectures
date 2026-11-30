import Green51TripleTransversalStars

/-! # Three blocks away from the distinguished point -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51ShellCompletions
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem three_blocks {k : ℕ} (size : Fintype.card J = 2 * k + 1) (hk : 4 ≤ k) (e : J) :
    ∃ E : Finset (Finset J),E.card ≤ 3 ∧ (∀ S ∈ E,S.card = k) ∧ (∀ S ∈ E,e ∉ S) ∧
      (∀ S ∈ E,∀ T ∈ E,(S ∩ T).Nonempty) ∧ (∀ i : J,∃ S ∈ E,i ∉ S) := by
  classical
  let Z := (univ : Finset J).erase e
  have zc : Z.card = 2 * k := by simp [Z,size]
  obtain ⟨U,hU,uc⟩ := exists_subset_card_eq (s := Z) (show k ≤ Z.card by omega)
  let V := Z \ U
  have vc : V.card = k := by dsimp [V];rw [card_sdiff_of_subset hU,zc,uc];omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  have c1 := card_erase_of_mem hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (U.erase x).card by omega)
  obtain ⟨yx,hyU⟩ := mem_erase.mp hy
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < V.card by omega)
  let P := V.erase z
  have pc : P.card = k - 1 := by simp [P,card_erase_of_mem hz,vc]
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by omega)
  have ne (i : J) (hi : i ∈ U) : i ∉ P := fun h => (mem_sdiff.mp (mem_of_mem_erase h : i ∈ V)).2 hi
  have noU : e ∉ U := fun h => notMem_erase _ _ (hU h)
  have noP : e ∉ P := fun h => notMem_erase _ _ (mem_sdiff.mp (mem_of_mem_erase h : e ∈ V)).1
  let B := insert x P
  let C := insert y P
  let E : Finset (Finset J) := {U,B,C}
  have split {S : Finset J} : S ∈ E ↔ S = U ∨ S = B ∨ S = C := by simp [E]
  have xu : x ≠ e := fun eq => noU (eq ▸ hx)
  have yu : y ≠ e := fun eq => noU (eq ▸ hyU)
  refine ⟨E,?_,?_,?_,?_,?_⟩
  · have a := card_insert_le U ({B,C} : Finset (Finset J))
    have b := card_insert_le B ({C} : Finset (Finset J))
    simp only [card_singleton] at b
    dsimp [E];omega
  · intro S h
    rcases split.mp h with rfl | rfl | rfl
    · exact uc
    · dsimp [B];rw [card_insert_of_notMem (ne _ hx),pc];omega
    · dsimp [C];rw [card_insert_of_notMem (ne _ hyU),pc];omega
  · intro S h
    rcases split.mp h with rfl | rfl | rfl
    · exact noU
    · simp [B,noP,Ne.symm xu]
    · simp [C,noP,Ne.symm yu]
  · intro S hs T ht
    have xb : x ∈ B := mem_insert_self ..
    have yc : y ∈ C := mem_insert_self ..
    have pb : p ∈ B := mem_insert_of_mem hp
    have pq : p ∈ C := mem_insert_of_mem hp
    rcases split.mp hs with rfl | rfl | rfl <;> rcases split.mp ht with rfl | rfl | rfl <;>
      first | exact ⟨x,mem_inter.mpr ⟨by assumption,by assumption⟩⟩
            | exact ⟨y,mem_inter.mpr ⟨by assumption,by assumption⟩⟩
            | exact ⟨p,mem_inter.mpr ⟨by assumption,by assumption⟩⟩
  · intro i
    by_cases hi : i ∈ U
    · by_cases ix : i = x
      · refine ⟨C,split.mpr (.inr (.inr rfl)),?_⟩
        simp [C,ix,yx.symm,ne _ hx]
      · exact ⟨B,split.mpr (.inr (.inl rfl)),by simp [B,ix,ne _ hi]⟩
    · exact ⟨U,split.mpr (.inl rfl),hi⟩

end Green51ShellCompletions

#print axioms Green51ShellCompletions.three_blocks
