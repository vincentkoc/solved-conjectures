import Green51DenseChartRanges

/-! # Dense reciprocal labels at a specified dyadic domain capacity -/

open scoped Pointwise

namespace Green51MultiplicativeRootSizes

open Finset Green50Downsets Green51SparseRootExamples Green51PossibleRootFibres Green51ReciprocalLabels
open scoped Classical Pointwise
variable {K : Type*} [Field K] [Module (ZMod 2) K] [Fintype K] [DecidableEq K]

theorem fixed_axes {m d : ℕ} (q : 2<Fintype.card K) (two : 2 ≤ m)
    (lo : Fintype.card K*(6+2^m)≤d) (hi : d≤Fintype.card K*(4*2^m)) :
    ∃ (S : Finset (K × (Cube 2 × Cube m))) (g : K × (Cube 2 × Cube m) → K), S.card=d ∧ CompleteOn S g := by
  have hm : 0 < m := by omega
  let X := Cube 2
  let Y := Cube m
  let e : Y := fun _ => 1
  have ne : e≠0 := fun h => one_ne_zero (congrFun h ⟨0,hm⟩)
  let L := horizontal X e
  let R := vertical X Y
  have lhs : L.Nonempty := ⟨(0,0),by simp [L,horizontal]⟩
  have sizeR : 2<R.card := by
    have pow := Nat.pow_le_pow_right (by decide : 0<2) two
    simp [R,vertical,Y,Cube]; omega
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp sizeR
  obtain ⟨s,ns,no⟩ := third_scale q
  let T := (univ : Finset K)×ˢ(L∪R)
  let g := reciprocalTag L s a b
  have all : CompleteOn T g := tag_complete lhs (axes_disjoint e)
    (fun _ h => mem_add.mpr (axes_cross e ne h)) ha hb hc ab ac.symm bc.symm ns no
  have sizeT : T.card=Fintype.card K*(6+2^m) := by
    rw [card_product,card_univ,axes_card e ne]
    simp only [X,Y,Cube,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    rw [show 2*2^2+2^m=(6+2^m)+2 by ring,Nat.add_sub_cancel]
  have cap : Fintype.card (K×(X×Y))=Fintype.card K*(4*2^m) := by simp [X,Y,Cube,Fintype.card_prod]
  obtain ⟨S,hS,_,sz⟩ := exists_subsuperset_card_eq (subset_univ T) (sizeT ▸ lo) (by rwa [card_univ,cap])
  exact ⟨S,g,sz,complete_mono hS all⟩

theorem dense_support {d : ℕ} (q : 2<Fintype.card K) (large : 32*Fintype.card K≤d) :
    ∃ (m : ℕ) (S : Finset (K × (Cube 2 × Cube m))) (g : K × (Cube 2 × Cube m) → K),
      S.card=d ∧ Fintype.card (K × (Cube 2 × Cube m)) < 2*d ∧ CompleteOn S g := by
  obtain ⟨m,hm,lo,hi,tw⟩ := tight_range Fintype.card_pos d large
  obtain ⟨S,g,sz,hg⟩ := fixed_axes q (by omega : 2 ≤ m) lo hi
  exact ⟨m,S,g,sz,by simpa [Cube,Fintype.card_prod] using tw,hg⟩

end Green51MultiplicativeRootSizes

#print axioms Green51MultiplicativeRootSizes.fixed_axes
#print axioms Green51MultiplicativeRootSizes.dense_support
