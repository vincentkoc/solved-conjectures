import Green33DilationSliceBounds
import Green33BinaryPopulationMass

/-! The global image budget controls each binary coset separately:
the complement already consumes its Cauchy--Schwarz minimum. -/
namespace Green33EvenOrderDefect
open Finset Green33TailEnergy Green33AsymmetricGap
open scoped Classical
variable {G K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup K] [Fintype K] [DecidableEq K]

omit [Fintype G] in
private theorem disjoint_parts (A B D:Finset G) (a:A⊆D) (b:B⊆D) (sep:Disjoint A B) (t:G):
    diffReps A t+diffReps B t≤diffReps D t:=by
  simp only [←finish_card]
  rw [←card_union_of_disjoint (sep.mono (filter_subset _ _) (filter_subset _ _))]
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with l|r
  · exact mem_filter.mpr ⟨a (mem_filter.mp l).1,a (mem_filter.mp l).2⟩
  · exact mem_filter.mpr ⟨b (mem_filter.mp r).1,b (mem_filter.mp r).2⟩

theorem binary_slice_energy (D:Finset G) (π:G→+K) (onto:Function.Surjective π)
    (φ:G→+G) (kill:∀ x,π (φ x)=0) (w:K) (s:G) (B:ℕ)
    (fiber:∀ z:G,(univ.filter (fun x=>φ x=z)).card≤B)
    (bd:∀ t,diffReps D t≤2+(if t=0 then D.card else 0)+(if t=s then 2 else 0)) :
    let T:=Fintype.card K
    let A:=cell D π w
    let C:=D\A
    (T-1)*(∑ z:G,(labeled A D φ z)^2)+2*T*C.card^2≤
      (T-1)*(2*(2*Fintype.card G+B*(D.card+2))+(D.card+2)*A.card) := by
  let T:=Fintype.card K
  let q:=Fintype.card G
  let A:=cell D π w
  let C:=D\A
  let U:=groupFiber π w
  let V:=(univ:Finset G)\U
  have hp:0<T:=Fintype.card_pos
  have qp:0<q:=Fintype.card_pos
  have vol:T*U.card=q:=equal_fibers π onto w
  have parts:V.card+U.card=q:=by simpa only [card_univ,V,q] using card_sdiff_add_card_eq_card (subset_univ U)
  have adjust:T*V.card=(T-1)*q:=by
    have eq:=congrArg (T*·) parts
    have t1:T-1+1=T:=by omega
    nlinarith only [eq,vol,congrArg (·*q) t1]
  have outside (a:G) (ha:a∈C) (b:G):a+φ b∈V:=by
    obtain ⟨hd,h⟩:=mem_sdiff.mp ha
    have miss:π a≠w:=fun eq=>h (mem_filter.mpr ⟨hd,eq⟩)
    simpa [V,U,groupFiber,kill] using miss
  have cs:=slice_floor C V φ outside
  let M (X:Finset G):=∑ t:G,diffReps X (φ t)
  have saved:T*C.card^2≤(T-1)*M C:=by
    apply Nat.le_of_mul_le_mul_left _ qp
    calc q*(T*C.card^2)=T*(q*C.card^2):=by ring
         _≤T*(V.card*M C):=Nat.mul_le_mul_left T cs
         _=q*((T-1)*M C):=by rw [←mul_assoc,adjust];ring
  have part:M A+M C≤M D:=by
    dsimp only [M];rw [←sum_add_distrib]
    apply sum_le_sum;intro t _
    exact disjoint_parts A C D (filter_subset _ _) sdiff_subset disjoint_sdiff (φ t)
  have roof:=slice_roof A D φ s bd
  have all:=image_budget D φ s B fiber bd
  change M D≤2*q+B*(D.card+2) at all
  change (∑ z:G,(labeled A D φ z)^2)≤2*M A+(D.card+2)*A.card at roof
  change (T-1)*(∑ z:G,(labeled A D φ z)^2)+2*T*C.card^2≤_
  have sum:=Nat.mul_le_mul_left (T-1) (part.trans all)
  have top:=Nat.mul_le_mul_left (T-1) roof
  change _≤(T-1)*(2*(2*q+B*(D.card+2))+(D.card+2)*A.card)
  nlinarith only [sum,top,saved]

#print axioms binary_slice_energy
end Green33EvenOrderDefect
