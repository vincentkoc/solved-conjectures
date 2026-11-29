import Green51FourReciprocalCharts
import Green51FibrePartnerIntervals

/-! # Choosing an arbitrary partner support with a linear field-size threshold -/

open scoped Pointwise

namespace Green51ReciprocalLabels

open Finset Green50Downsets Green51SparseRootExamples Green51PossibleRootFibres
open scoped Classical Pointwise
variable {K : Type*} [Field K] [Module (ZMod 2) K] [Fintype K] [DecidableEq K]

theorem reciprocal_support {d : ℕ} (q : 2<Fintype.card K) (lower : 10*Fintype.card K≤d) :
    ∃ (m : ℕ) (S : Finset (K × (Cube 2 × Cube m))) (g : K × (Cube 2 × Cube m) → K),
      S.card=d ∧ CompleteOn S g := by
  obtain ⟨m,hm,lo,hi⟩ := axis_range Fintype.card_pos lower
  have two : 2 ≤ m := by
    by_contra! no
    have eq : m=1 := by omega
    subst m; omega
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
  exact ⟨m,S,g,sz,complete_mono hS all⟩

end Green51ReciprocalLabels

#print axioms Green51ReciprocalLabels.reciprocal_support
