import Green51ExtensionBits
import Green51FrameObstructions
import Green51FourSpaceMasks

/-! # Soundness of the one-point extension table -/

open Finset Green50Downsets Green51SystematicChecks Green51FrameGrowth Green51FrameMaps
open Green51FrameExtension Green51TenDimensions Green51TwentyOrbitClassification
open Green51FrameObstructions Green51ExtensionBits
open scoped Classical Pointwise
namespace Green51FrameTables
local notation "F" => ZMod 2
local notation "V" => Cube 12

private theorem orbit_symm {A B : Finset V} (rel : SameOrbit A B) : SameOrbit B A := by
  obtain ⟨g,t,rfl⟩ := rel
  refine ⟨g.symm,-g.symm t,?_⟩
  rw [image_image]
  have eq : (fun x:V => g.symm x + -g.symm t) ∘ (fun x => g x+t)=id := by
    funext x
    simp [Function.comp_apply,add_assoc]
  rw [eq,image_id]

def Reach (a : List ℕ) (next : List (Finset V)) (x : ℕ) : Prop :=
  ∃ C∈next, SameOrbit (insert (point 12 x) (sites a)) C

theorem representative {a b : List ℕ} {next : List (Finset V)} {x t : ℕ} {c : Columns}
    (h : ((x::a).map (applyWord t c)).toFinset=b.toFinset)
    (spans : frame⊆sites b) (mem : sites b∈next) : Reach a next x := by
  obtain ⟨g,v,h,_⟩ := certificate _ _ _ _ h spans
  have eq : sites (x::a)=insert (point 12 x) (sites a) := by simp [sites]
  exact ⟨_,mem,g,v,eq ▸ h⟩

theorem propagate {a : List ℕ} {next : List (Finset V)} (spans : frame⊆sites a)
    (m : ℕ × Columns) (perm : (a.map (applyWord m.1 m.2)).toFinset=a.toFinset) :
    ∀ x,Reach a next x → Reach a next (applyWord m.1 m.2 x) := by
  obtain ⟨g,v,h,action⟩ := certificate a a m.1 m.2 perm spans
  intro x hx
  obtain ⟨C,mem,rel⟩ := hx
  refine ⟨C,mem,orbit_trans (orbit_symm (show SameOrbit (insert (point 12 x) (sites a))
    (insert (point 12 (applyWord m.1 m.2 x)) (sites a)) from ⟨g,v,?_⟩)) rel⟩
  rw [image_insert,h,action]

theorem complete {a roots : List ℕ} {next : List (Finset V)}
    {maps : List (ℕ × Columns)} {tape : List (ℕ × ℕ)}
    (spans : frame⊆sites a) (nd : (a.map (point 12)).Nodup)
    (valid : ∀ m∈maps,(a.map (applyWord m.1 m.2)).toFinset=a.toFinset)
    (rep : ∀ x∈roots,Reach a next x)
    (all : bits (forbidden a) ||| run maps tape (bits roots)=2^4096-1)
    (y : V) (fresh : y∉sites a) (avoid : ¬∃ p,FlatAt (insert y (sites a)) p) :
    ∃ C∈next,SameOrbit (insert y (sites a)) C := by
  let x := Green51FourSpace.encode y
  have h : point 12 x=y := Green51FourSpace.decode_encode y
  have large := card_le_card spans
  rw [frame_card] at large
  have absent := outside a nd x (h ▸ fresh) (by omega) (h ▸ avoid)
  have bit : (bits (forbidden a)).testBit x=false := by
    cases v:(bits (forbidden a)).testBit x
    · rfl
    · exact (absent ((bits_spec _ _).mp v)).elim
  have found := exhaustive all x (Green51FourSpace.encode_lt y) bit
  have hx := run_sound (Reach a next) maps (fun m hm => propagate spans m (valid m hm))
    tape (bits roots) (fun i hi => rep i ((bits_spec _ _).mp hi)) x found
  simpa only [Reach,h] using hx

end Green51FrameTables
#print axioms Green51FrameTables.complete
