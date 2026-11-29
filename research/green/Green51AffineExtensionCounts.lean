import Green51ElevenExtensionSums

/-! # Affine changes preserve the physical set of one-point extensions -/

open Finset Green50Downsets Green51TenDimensions
open scoped Classical Pointwise
namespace Green51SixteenSites
local notation "F" => ZMod 2
local notation "V" => Cube 11

private theorem flat_motion (A : Finset V) (g : V ≃ₗ[F] V) (t : V) :
    (∃p,FlatAt (A.image (fun y => g y+t)) p) ↔ ∃p,FlatAt A p := by
  have im : A.image (fun y => g y+t) = (A.image g).image (fun y => t+y) := by
    rw [image_image];exact image_congr (fun y _ => add_comm _ _)
  have move (p : V) : FlatAt (A.image (fun y => g y+t)) (g p) ↔ FlatAt A p := by
    rw [im,←flat_image g.toLinearMap g.injective A p]
    unfold FlatAt
    rw [Green51PairedTypes.translated_double]
    rfl
  constructor
  · rintro ⟨q,hq⟩;obtain ⟨p,rfl⟩ := g.surjective q;exact ⟨p,(move p).mp hq⟩
  · rintro ⟨p,hp⟩;exact ⟨g p,(move p).mpr hp⟩

/-- An affine motion carries every admissible insertion to the corresponding physical insertion. -/
theorem mem_extensions_image (A : Finset V) (g : V ≃ₗ[F] V) (t x : V) :
    g x+t∈extensions (A.image (fun y => g y+t)) ↔ x∈extensions A := by
  classical
  let f (x : V) := g x+t
  have inj : Function.Injective f := fun _ _ h => g.injective (add_right_cancel h)
  change f x∈extensions (A.image f) ↔ x∈extensions A
  simp only [extensions,mem_filter,mem_univ,true_and]
  have inA : f x∈A.image f ↔ x∈A := by
    constructor
    · rintro h;obtain ⟨y,hy,eq⟩ := mem_image.mp h;exact inj eq ▸ hy
    · exact mem_image_of_mem f
  rw [inA,←image_insert]
  exact and_congr_right (fun _ => not_congr (flat_motion (insert x A) g t))

theorem extension_count_image (A : Finset V) (g : V ≃ₗ[F] V) (t : V) :
    (extensions A).card=(extensions (A.image (fun y => g y+t))).card := by
  classical
  let f (x : V) := g x+t
  have inj : Function.Injective f := fun _ _ h => g.injective (add_right_cancel h)
  have key (x : V) : f x∈extensions (A.image f) ↔ x∈extensions A := mem_extensions_image A g t x
  apply card_bij (fun x _ => f x)
  · intro x hx;exact (key x).mpr hx
  · intro _ _ _ _ eq;exact inj eq
  · intro y hy
    obtain ⟨x,h⟩ := g.surjective (y-t)
    have eq : f x=y := by simp [f,h]
    exact ⟨x,(key x).mp (eq.symm ▸ hy),eq⟩
end Green51SixteenSites
#print axioms Green51SixteenSites.mem_extensions_image
#print axioms Green51SixteenSites.extension_count_image
