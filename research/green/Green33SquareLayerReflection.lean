import Green33TilingBalancedLayers
import Green33ReflectedDifferenceTargets

/-! At exact equality the parity layers tile by unique mixed sums.
Consequently any reflection of the full basis preserves each layer. -/
namespace Green33TotientObstruction
open Finset Green33ReflectedLayers Green33SingerBlockingLayers Green33TilingObstruction
open scoped Classical Pointwise

private theorem coordinates (v:ℕ+) (A B:Finset (ZMod v)) (a:ZMod v) :
    (doubleHom v a∈split A B ↔ a∈A) ∧ (1+doubleHom v a∈split A B ↔ a∈B) := by
  let f:=doubleHom v
  have inj:Function.Injective f:=(double_coordinates v 0).1
  have apart (x y:ZMod v):f x≠1+f y:=(double_coordinates v y).2.1 x
  constructor
  · constructor
    · intro h;rcases mem_union.mp h with h|h
      · obtain ⟨x,hx,e⟩:=mem_image.mp h;exact inj e ▸ hx
      obtain ⟨x,_,e⟩:=mem_image.mp h;exact (apart a x e.symm).elim
    exact fun h=>mem_union_left _ (mem_image_of_mem _ h)
  constructor
  · intro h;rcases mem_union.mp h with h|h
    · obtain ⟨x,_,e⟩:=mem_image.mp h;exact (apart x a e).elim
    obtain ⟨x,hx,e⟩:=mem_image.mp h;exact inj (add_left_cancel e) ▸ hx
  exact fun h=>mem_union_right _ (mem_image_of_mem _ h)

/-- A reflection preserves the two parity layers or interchanges them. -/
theorem layer_axes (v:ℕ+) (A B:Finset (ZMod v)) (c:ZMod (2*v.val)) (stable:reflected (split A B) c) :
    (∃ s:ZMod v,reflected A s ∧ reflected B (s-1)) ∨
    ∃ s:ZMod v,(∀ a∈A,s-a∈B) ∧ (∀ b∈B,s-b∈A) := by
  let f:=doubleHom v
  have two:f 1=1+1:=by simpa [f] using (double_coordinates v 0).2.2
  have all:split (univ:Finset (ZMod v)) univ=univ:=by
    apply eq_univ_of_card
    rw [split_card,card_univ,ZMod.card,ZMod.card];omega
  have mem:c∈split (univ:Finset (ZMod v)) univ:=all ▸ mem_univ _
  rcases mem_union.mp mem with ec|oc
  · obtain ⟨s,_,eq⟩:=mem_image.mp ec
    change f s=c at eq
    refine Or.inl ⟨s,fun a ha=>?_,fun b hb=>?_⟩
    · apply (coordinates v A B _).1.mp
      change f (s-a)∈_
      rw [map_sub,eq]
      exact stable _ ((coordinates v A B a).1.mpr ha)
    apply (coordinates v A B _).2.mp
    change 1+f (s-1-b)∈_
    have axis:1+f (s-1-b)=c-(1+f b):=by rw [map_sub,map_sub,two,eq];abel
    rw [axis]
    exact stable _ ((coordinates v A B b).2.mpr hb)
  obtain ⟨s,_,eq⟩:=mem_image.mp oc
  change 1+f s=c at eq
  have other (a:ZMod v) (ha:a∈A):s-a∈B:=by
    apply (coordinates v A B _).2.mp
    change 1+f (s-a)∈_
    have axis:1+f (s-a)=c-f a:=by rw [map_sub,←eq];abel
    rw [axis];exact stable _ ((coordinates v A B a).1.mpr ha)
  refine Or.inr ⟨s,other,?_⟩
  intro b hb
  apply (coordinates v A B _).1.mp
  change f (s-b)∈_
  have axis:f (s-b)=c-(1+f b):=by rw [map_sub,←eq];abel
  rw [axis];exact stable _ ((coordinates v A B b).2.mpr hb)

theorem layer_reflections (v:ℕ+) (A B:Finset (ZMod v)) (large:1<A.card) (tile:direct A B)
    (c:ZMod (2*v.val)) (stable:reflected (split A B) c) :
    ∃ s:ZMod v,reflected A s ∧ reflected B (s-1) := by
  rcases layer_axes v A B c stable with first|⟨s,other,_⟩
  · exact first
  obtain ⟨a,ha,b,hb,ne⟩:=one_lt_card.mp large
  have same:((⟨a,ha⟩,⟨s-a,other a ha⟩):A×B)=(⟨b,hb⟩,⟨s-b,other b hb⟩):=by
    apply tile.injective
    change a+(s-a)=b+(s-b);abel
  exact (ne (congrArg (fun pair:A×B=>(pair.1:ZMod v)) same)).elim

/-- The two reflected self-sums share a center after the carry; hence
their difference sets cover the quotient. -/
theorem differences_cover {G:Type*} [AddCommGroup G] (A B:Finset G) (s a b:G)
    (left:reflected A (s-a)) (right:reflected B (s-b)) (cover:layerCover A B a b)
    (z:G) : (∃ u∈A,∃ v∈A,u-v=z) ∨ (∃ u∈B,∃ v∈B,u-v=z) := by
  rcases cover (s+z) with ⟨x,hx,y,hy,eq⟩|⟨x,hx,y,hy,eq⟩
  · refine Or.inl ⟨x,hx,_,left y hy,?_⟩
    calc x-(s-a-y)=(a+(x+y))-s:=by abel
         _=z:=by rw [eq];abel
  refine Or.inr ⟨x,hx,_,right y hy,?_⟩
  calc x-(s-b-y)=(b+(x+y))-s:=by abel
       _=z:=by rw [eq];abel

#print axioms layer_reflections
#print axioms differences_cover
end Green33TotientObstruction
