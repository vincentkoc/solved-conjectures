import Green33EllipseSecantEncoding
import Green33ApproximateCovers

/-! Exact finite correspondence between cyclic strict sums and the directions
determined by points on a nonsplit ellipse. -/

open Finset Green33AffineSecants Green33ApproximateCovers

namespace Green33NormOne

variable {F : Type*} [Field F] [Fintype F] (D : F) [Fact (∀ r : F, r^2≠D+0*r)]

theorem unitary_card (odd : (2:F)≠0) : Nat.card (unitary (Plane D))=Fintype.card F+1 := by
  rw [← Nat.card_congr (pencilEquiv D odd),Nat.card_eq_fintype_card,Fintype.card_option]

private noncomputable def powers {N : ℕ+} (hN : N.val=Fintype.card F+1) (odd : (2:F)≠0) :
    ZMod N ≃+ Additive (unitary (Plane D)) := by
  let _ : Finite (Plane D) := Finite.of_equiv (F×F) (QuadraticAlgebra.equivProd D 0).symm
  let _ : IsCyclic (unitary (Plane D)) := isCyclic_of_injective Unitary.toUnits Unitary.toUnits_injective
  apply addEquivOfAddCyclicCardEq
  rw [Nat.card_congr (Additive.toMul : Additive (unitary (Plane D)) ≃ unitary (Plane D)),
    unitary_card D odd,Nat.card_eq_fintype_card,ZMod.card,hN]

/-- A labelling of the actual affine ellipse and of every projective direction
which takes the secant direction of any two distinct labels to their sum. -/
theorem ellipse_encoding (odd : (2:F)≠0) {N : ℕ+} (hN : N.val=Fintype.card F+1) :
    ∃ g : ZMod N ↪ F × F, ∃ f : Option F ≃ ZMod N,
      (∀ v : F × F, v∈Set.range g ↔ v.1^2-D*v.2^2=1) ∧
      ∀ x y : ZMod N, x≠y → f (Green33AffineSecants.slope (g x) (g y))=x+y := by
  let e := powers D hN odd
  let u := e.toEquiv.trans Additive.toMul
  let g : ZMod N ↪ F×F := u.toEmbedding.trans ⟨coordinates D,coordinates_injective D⟩
  let f := (pencilEquiv D odd).trans u.symm
  refine ⟨g,f,?_,?_⟩
  · intro v
    rw [← on_ellipse D]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨u x,rfl⟩
    · rintro ⟨t,rfl⟩
      exact ⟨u.symm t,congrArg (coordinates D) (u.apply_symm_apply t)⟩
  · intro x y ne
    apply u.injective
    change u (u.symm (pencil D _)) = u (x+y)
    rw [Equiv.apply_symm_apply]
    exact (slope_product D odd (u x) (u y) (fun eq => ne (u.injective eq))).trans (e.map_add x y).symm

omit [Fintype F] in
/-- The entire finite set of secant directions identifies with the strict
sumset, so all missing labels and their cardinalities agree. -/
theorem strict_direction_sets {N : ℕ+} (g : ZMod N ↪ F×F) (f : Option F ≃ ZMod N)
    (chords : ∀ x y, x≠y → f (Green33AffineSecants.slope (g x) (g y))=x+y)
    (A : Finset (ZMod N)) : (directions (A.map g)).map f.toEmbedding=strictSums A := by
  classical
  ext z
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_map.mp h
    obtain ⟨a,ha,b,hb,ne,rfl⟩ := mem_directions.mp hm
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
    have n : x≠y := fun h => ne (congrArg g h)
    exact mem_strictSums.mpr ⟨x,hx,y,hy,n,(chords x y n).symm⟩
  · intro h
    obtain ⟨x,hx,y,hy,ne,rfl⟩ := mem_strictSums.mp h
    refine mem_map.mpr ⟨_,mem_directions.mpr ⟨g x,mem_map.mpr ⟨x,hx,rfl⟩,
      g y,mem_map.mpr ⟨y,hy,rfl⟩,fun eq => ne (g.injective eq),rfl⟩,chords x y ne⟩

end Green33NormOne

#print axioms Green33NormOne.unitary_card
#print axioms Green33NormOne.ellipse_encoding
#print axioms Green33NormOne.strict_direction_sets
