import Green51ColoredMatchingFamilies
import Green51SparseCosetOccupancy

/-! # Disjoint sampled edges with distinct prescribed sums -/

open scoped Pointwise

open Finset Green51SparseFlatMatchings
namespace Green51TypicalGraphDoubles
open scoped Classical
variable {V X Y Z : Type*} [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [DecidableEq Z]

noncomputable def rainbow_families (C : Finset (Finset V)) (g : Finset V → Z) (U : Finset Z) (t : ℕ) :=
  ((U.powersetCard t).biUnion (sections C g)).filter separated

noncomputable def rainbow_hits (e : V ≃ X × Y) (C : Finset (Finset V)) (g : Finset V → Z)
    (U : Finset Z) (t : ℕ) :=
  (rainbow_families C g U t).biUnion fun P => containing e (P.biUnion id)

theorem rainbow_bound (e : V ≃ X × Y) (C : Finset (Finset V)) (g : Finset V → Z)
    (U : Finset Z) (t B : ℕ) (two : ∀ w ∈ C, w.card=2)
    (size : ∀ z ∈ U, (C.filter (g · = z)).card ≤ B) :
    (rainbow_hits e C g U t).card * Fintype.card Y^(t*2) ≤
      (U.card.choose t * B^t) * Fintype.card Y^Fintype.card X := by
  classical
  let W := rainbow_families C g U t
  have each (P) (hP : P ∈ W) : (P.biUnion id).card=t*2 := by
    obtain ⟨part,sep⟩ := mem_filter.mp hP
    obtain ⟨T,hT,hP⟩ := mem_biUnion.mp part
    obtain ⟨sub,im,inj⟩ := mem_filter.mp hP
    have sz := (card_image_of_injOn inj).symm.trans ((congrArg Finset.card im).trans (mem_powersetCard.mp hT).2)
    rw [card_biUnion (s:=P) (t:=id) (fun _ hx _ hy hn => sep _ hx _ hy hn)]
    calc
      _ = ∑ _ ∈ P, 2 := sum_congr rfl (fun w hw => two _ ((mem_powerset.mp sub) hw))
      _ = _ := by simp [sz]
  have prob (P) (hp : P ∈ W) := (each P hp) ▸ forced_bound e (P.biUnion id)
  have count : W.card ≤ U.card.choose t*B^t := (card_filter_le ..).trans (labeled_count C g U t B size)
  exact (scaled_union_le W _ _ _ prob).trans (Nat.mul_le_mul_right _ count)

theorem rainbow_mem {e : V ≃ X × Y} {f : X → Y} {C P : Finset (Finset V)} {g : Finset V → Z}
    {U : Finset Z} {t : ℕ} (sub : P ⊆ C) (sep : separated P) (big : t ≤ P.card)
    (cover : ∀ w ∈ P, w ⊆ sample e f) (labels : ∀ w ∈ P, g w ∈ U) (inj : Set.InjOn g P) :
    f ∈ rainbow_hits e C g U t := by
  classical
  obtain ⟨T,hT,sz⟩ := exists_subset_card_eq big
  have it : Set.InjOn g T := fun _ hx _ hy => inj (hT hx) (hT hy)
  have choice : T.image g ∈ U.powersetCard t := mem_powersetCard.mpr
    ⟨(fun _ hx => by obtain ⟨w,hw,rfl⟩ := mem_image.mp hx;exact labels _ (hT hw)),(card_image_of_injOn it).trans sz⟩
  refine mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨T.image g,choice,mem_filter.mpr ⟨mem_powerset.mpr (hT.trans sub),rfl,it⟩⟩,
    (fun x hx y hy => sep x (hT hx) y (hT hy))⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro x hx
  obtain ⟨w,hw,hx⟩ := mem_biUnion.mp hx
  exact cover _ (hT hw) hx

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.rainbow_families
#print axioms Green51TypicalGraphDoubles.rainbow_hits
#print axioms Green51TypicalGraphDoubles.rainbow_bound
#print axioms Green51TypicalGraphDoubles.rainbow_mem
