import Green12RootedStarEmbedding

/-! # Nine edge labels and one vertex determine the entire ordered tuple -/

namespace Green12LadderSpanningPath

open Finset Green12RootedStarEmbedding

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def labels (z : (Fin 5 → G) × (Fin 5 → G)) : G × (Fin 5 → G) × (Fin 4 → G) :=
  (z.2 0,fun i => z.1 i+z.2 i,fun j => z.1 j.castSucc+z.2 j.succ)

omit [Fintype G] [DecidableEq G] in
theorem labels_injective : Function.Injective (labels (G:=G)) := by
  intro z w h
  have h0 : z.2 0=w.2 0 := congrArg Prod.fst h
  have diag (i) : z.1 i+z.2 i=w.1 i+w.2 i := congrArg (fun t : G × (Fin 5 → G) × (Fin 4 → G) => t.2.1 i) h
  have edge (j : Fin 4) : z.1 j.castSucc+z.2 j.succ=w.1 j.castSucc+w.2 j.succ :=
    congrArg (fun t : G × (Fin 5 → G) × (Fin 4 → G) => t.2.2 j) h
  have hy (i : Fin 5) : z.2 i=w.2 i := by
    induction i using Fin.induction with
    | zero => exact h0
    | succ j ih =>
      have da := diag j.castSucc
      rw [ih] at da
      have dx := add_right_cancel da
      have ca := edge j
      rw [dx] at ca
      exact add_left_cancel ca
  apply Prod.ext _ (funext hy)
  funext i
  have da := diag i
  rw [hy i] at da
  exact add_right_cancel da

theorem upper (A : Finset G) : (tuples A).card ≤ Fintype.card G*A.card^9 := by
  classical
  let D := Fintype.piFinset (fun _ : Fin 5 => A)
  let E := Fintype.piFinset (fun _ : Fin 4 => A)
  let U := (univ : Finset G) ×ˢ (D ×ˢ E)
  have maps : Set.MapsTo (labels (G:=G)) (tuples A) U := by
    intro z hz
    have ok := (mem_filter.mp hz).2
    refine mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨?_,?_⟩⟩
    · exact Fintype.mem_piFinset.mpr fun i => ok i i (by simp)
    · apply Fintype.mem_piFinset.mpr
      intro j
      have eq : j.succ = j.castSucc+1 := by fin_cases j <;> rfl
      exact ok j.castSucc j.succ (mem_insert.mpr (.inr (mem_insert.mpr (.inl eq))))
  have le := card_le_card_of_injOn _ maps (labels_injective (G:=G)).injOn
  simpa [U,D,E,Fintype.card_piFinset,←pow_add] using le

end Green12LadderSpanningPath

#print axioms Green12LadderSpanningPath.labels
#print axioms Green12LadderSpanningPath.labels_injective
#print axioms Green12LadderSpanningPath.upper
