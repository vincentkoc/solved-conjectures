import Green33EllipseCyclicSecants

/-! Finite transfer in both directions for an ellipse with arbitrary extra points. -/

open Finset Green33AffineSecants Green33ApproximateCovers Green33StrictReduction
open scoped Classical

namespace Green33NormOne

variable {F : Type*} [Field F] [Fintype F]

/-- For a complete direction labelling by a cyclic group, retain precisely the
points in its chart and charge every lost direction to a removed endpoint. -/
theorem chart_budget {N : ℕ+} (g : ZMod N ↪ F×F) (f : Option F ≃ ZMod N)
    (chords : ∀ x y, x≠y → f (Green33AffineSecants.slope (g x) (g y))=x+y)
    (P : Finset (F×F)) :
    ∃ A : Finset (ZMod N), let r := (P.filter (fun a => a∉Set.range g)).card
      A.card+r=P.card ∧ (strictSums A)ᶜ.card ≤ (directions P)ᶜ.card+r*P.card := by
  classical
  let A := univ.filter (fun x => g x∈P)
  let Q := P.filter (fun a => a∈Set.range g)
  have im : A.map g=Q := by
    ext a
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2,⟨x,rfl⟩⟩
    · intro h
      obtain ⟨hp,x,rfl⟩ := mem_filter.mp h
      exact mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
  have parts := card_filter_add_card_filter_not (s:=P) (p:=fun a => a∈Set.range g)
  have qcard : A.card=Q.card := by rw [←im,card_map]
  have rest : P\Q=P.filter (fun a => a∉Set.range g) := by
    ext a
    by_cases ha : a∈P <;> simp [Q,ha]
  refine ⟨A,qcard ▸ parts,?_⟩
  have dir := strict_direction_sets g f chords A
  rw [im] at dir
  have cmp : (strictSums A)ᶜ.card=(directions Q)ᶜ.card := by
    rw [card_compl,card_compl,←dir,card_map,Fintype.card_congr f]
  have h := deletion_loss (P:=P) (S:=Q)
  rwa [cmp,←rest]

variable (D : F) [Fact (∀ r : F, r^2≠D+0*r)]

/-- There is no missing axis in the ellipse chart. The cyclic group
has one more element than the field. -/
theorem ellipse_budget (odd : (2:F)≠0) {N : ℕ+} (hN : N.val=Fintype.card F+1)
    (P : Finset (F × F)) :
    ∃ A : Finset (ZMod N), let r := (P.filter (fun a => a.1^2-D*a.2^2≠1)).card
      A.card+r=P.card ∧ (strictSums A)ᶜ.card ≤ (directions P)ᶜ.card+r*P.card := by
  classical
  obtain ⟨g,f,range,chords⟩ := ellipse_encoding D odd hN
  simpa only [range] using chart_budget g f chords P

theorem ellipse_cover (odd : (2:F)≠0) {N : ℕ+} (hN : N.val=Fintype.card F+1)
    {A : Finset (ZMod N)} (hA : StrictCover A) :
    ∃ P : Finset (F × F), P.card=A.card ∧ directions P=univ ∧
      ∀ a∈P, a.1^2-D*a.2^2=1 := by
  classical
  obtain ⟨g,f,range,chords⟩ := ellipse_encoding D odd hN
  refine ⟨A.map g,card_map _,?_,?_⟩
  · apply eq_univ_of_forall
    intro m
    obtain ⟨x,hx,y,hy,ne,hs⟩ := hA (f m)
    exact mem_directions.mpr ⟨_,mem_map.mpr ⟨x,hx,rfl⟩,_,mem_map.mpr ⟨y,hy,rfl⟩,
      fun eq => ne (g.injective eq),f.injective ((chords x y ne).trans hs)⟩
  · intro a ha
    obtain ⟨x,_,rfl⟩ := mem_map.mp ha
    exact (range _).mp ⟨x,rfl⟩

end Green33NormOne

#print axioms Green33NormOne.chart_budget
#print axioms Green33NormOne.ellipse_budget
#print axioms Green33NormOne.ellipse_cover
