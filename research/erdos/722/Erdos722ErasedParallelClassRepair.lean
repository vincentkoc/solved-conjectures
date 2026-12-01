import Erdos722ErasedDirectionSecants

/-! Erasing an entire parallel class of line tests still forces all
lines to map onto target lines for rectangular finite-field embeddings. -/
namespace Erdos722.ErasedDirections
open Set SublinePencils
variable {K L : Type*} [Field K] [Field L] [Finite L]

theorem repair_secant (E : Subfield K) (F : Subfield L) (f : K ↪ L) (proper : E≠⊤)
    (equal : Nat.card E=Nat.card F) (c : E) (c0 : c≠0) (c1 : c≠1) (x y : K) (ne : x≠y)
    (test : mapsOtherDirections E F f (y-x)) : f '' line E x y=line F (f x) (f y) := by
  let d := y-x
  have d0 : d≠0 := sub_ne_zero.mpr ne.symm
  obtain ⟨w,out⟩ := outside_axis proper d0
  let g := coord E x d w
  let T := chartFlat E F f x d w
  have full := plane_image_full E F f x d w d0 out equal test c c0 c1
  have hx : f x∈T := by
    have h := plane_image_subset E F f x d w out test c c0 c1 0 0
    simpa only [coord,add_zero,Subfield.coe_zero,zero_mul] using h
  have hy : f y∈T := by
    have h := plane_image_subset E F f x d w out test c c0 c1 (-1) 1
    simpa only [coord,neg_add_cancel,Subfield.coe_zero,Subfield.coe_one,zero_mul,one_mul,add_zero,d,add_sub_cancel] using h
  have incl : line F (f x) (f y)⊆f '' line E x y := by
    intro z hz
    have hT : z∈T := flat_closed F _ _ _ hx hy hz
    change z∈chartFlat E F f x d w at hT
    rw [←full] at hT
    obtain ⟨⟨i,j⟩,eq⟩ := hT
    let a := g i j
    change f a=z at eq
    refine ⟨a,?_,eq⟩
    by_contra bad
    have dir := (line_from_base E x y a).not.mp bad
    have ax : a≠x := fun e ↦ bad (by rw [e];exact ⟨0,by simp⟩)
    have hz' : f y∈line F (f x) (f a) := reverse_secant F (f.injective.ne ax) (eq ▸ hz)
    rw [←test x a dir] at hz'
    obtain ⟨b,hb,eqb⟩ := hz'
    have by' := f.injective eqb
    exact bad (reverse_secant E ne.symm (by rwa [←by']))
  apply (eq_of_subset_of_ncard_le incl _ (Set.toFinite _)).symm
  rw [ncard_image_of_injective _ f.injective,affine_line_size E ne,affine_line_size F (f.injective.ne ne),equal]

theorem repair_parallel_class (E : Subfield K) (F : Subfield L) (f : K ↪ L) (d : K)
    (proper : E≠⊤) (equal : Nat.card E=Nat.card F) (c : E) (c0 : c≠0) (c1 : c≠1)
    (test : mapsOtherDirections E F f d) (x y : K) (ne : x≠y) :
    f '' line E x y=line F (f x) (f y) := by
  by_cases onAxis : y-x∈axis E 0 d
  · apply repair_secant E F f proper equal c c0 c1 x y ne
    intro a b good
    exact test a b ((axis_same E (sub_ne_zero.mpr ne.symm) onAxis) ▸ good)
  · exact test x y onAxis

#print axioms repair_secant
#print axioms repair_parallel_class
end Erdos722.ErasedDirections
