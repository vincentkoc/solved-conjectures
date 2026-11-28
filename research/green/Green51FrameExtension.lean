import Green51FrameGrowth

/-! # Growing a catalogue by a single point -/

open Finset Green50Downsets Green51TenDimensions Green51TwentyOrbitClassification
open Green51FrameGrowth
open scoped Classical Pointwise
namespace Green51FrameExtension
local notation "F" => ZMod 2
local notation "V" => Cube 12

theorem orbit_refl (A : Finset V) : SameOrbit A A := by
  exact ⟨LinearEquiv.refl F V,0,by simp⟩

theorem orbit_trans {A B C : Finset V} (u : SameOrbit A B) (v : SameOrbit B C) :
    SameOrbit A C := by
  obtain ⟨g,t,rfl⟩ := u
  obtain ⟨h,s,rfl⟩ := v
  refine ⟨g.trans h,h t+s,?_⟩
  rw [image_image]
  congr 1
  funext x
  simp [Function.comp_apply,add_assoc]

theorem preserves_avoidance {A B : Finset V} (h : SameOrbit A B)
    (avoid : ¬∃ p, FlatAt A p) : ¬∃ p, FlatAt B p := by
  obtain ⟨g,t,rfl⟩ := h
  rintro ⟨p,hp⟩
  obtain ⟨x,rfl⟩ := g.surjective p
  apply avoid
  refine ⟨x,(flat_image g.toLinearMap g.injective A x).mp ?_⟩
  have eq : A.image (fun y => g y+t) = (A.image g).image (fun y => t+y) := by
    rw [image_image]
    congr 1
    funext y
    simp [Function.comp_apply,add_comm]
  rw [eq] at hp
  unfold FlatAt at hp ⊢
  rwa [Green51PairedTypes.translated_double] at hp

def Covers (n : ℕ) (catalogue : List (Finset V)) : Prop :=
  ∀ A : Finset V, A.card=n → frame⊆A → (¬∃ p,FlatAt A p) →
    ∃ B∈catalogue, SameOrbit A B

theorem base : Covers 13 [frame] := by
  intro A size sub _
  have eq : frame=A := eq_of_subset_of_card_le sub (by rw [size,frame_card])
  exact ⟨frame,by simp,eq ▸ orbit_refl frame⟩

/-- Transport an added point through the affine equivalence of a predecessor
that contains the frame. -/
theorem grow {n : ℕ} {old next : List (Finset V)} (num : 13≤n)
    (prev : Covers n old)
    (step : ∀ B∈old, ∀ x∉B, (¬∃ p,FlatAt (insert x B) p) →
      ∃ C∈next, SameOrbit (insert x B) C) : Covers (n+1) next := by
  classical
  intro A size sub avoid
  have proper : frame ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨sub,by
    intro eq
    have := frame_card
    rw [eq,size] at this
    omega⟩
  obtain ⟨x,hx,out⟩ := exists_of_ssubset proper
  have eraseSub : frame ⊆ A.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨fun h => out (h ▸ hy),sub hy⟩
  obtain ⟨B,hB,g,t,h⟩ := prev (A.erase x) (by rw [card_erase_of_mem hx,size]; omega)
    eraseSub (fun ⟨p,hp⟩ => avoid ⟨p,Green51FlatSections.flat_mono (erase_subset _ _) hp⟩)
  let f (y:V) := g y+t
  have inj : Function.Injective f := fun a b hab => g.injective (add_right_cancel hab)
  have absent : f x ∉ B := by
    rw [←h]
    rintro hy
    obtain ⟨y,hy,eq⟩ := mem_image.mp hy
    exact (mem_erase.mp hy).1 (inj eq)
  have image : A.image f = insert (f x) B := by
    calc A.image f = (insert x (A.erase x)).image f := by rw [insert_erase hx]
         _ = _ := by rw [image_insert]; exact congrArg (insert (f x)) h
  have rel : SameOrbit A (insert (f x) B) := ⟨g,t,image⟩
  obtain ⟨C,hC,v⟩ := step B hB (f x) absent (preserves_avoidance rel avoid)
  exact ⟨C,hC,orbit_trans rel v⟩

theorem covers_all {catalogue : List (Finset V)} (cover : Covers 20 catalogue)
    (A : Finset V) (size : A.card=20) (avoid : ¬∃ p,FlatAt A p) :
    ∃ B∈catalogue, SameOrbit A B := by
  obtain ⟨B,⟨g,t,h⟩,hf⟩ := normalize A
    (Green51FlatSections.columns_span Green51NineteenLabels.nineteen_affine (by decide) A (by omega) avoid)
  have rel : SameOrbit A B := ⟨g,t,h⟩
  have inj : Function.Injective (fun y => g y+t) := fun _ _ e => g.injective (add_right_cancel e)
  obtain ⟨C,mem,v⟩ := cover B (by rw [←h,card_image_of_injective _ inj,size]) hf
    (preserves_avoidance rel avoid)
  exact ⟨C,mem,orbit_trans rel v⟩

end Green51FrameExtension
#print axioms Green51FrameExtension.grow
#print axioms Green51FrameExtension.covers_all
