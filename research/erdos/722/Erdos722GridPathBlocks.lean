import Erdos722FourByFourGridRigidity
import Erdos722VisiblePencilSecants

/-! Complete a finite parametrized affine line by adjoining infinity.
Its target block test is exactly the full target affine-line condition. -/
namespace Erdos722.TransversalGrids
open Set Finset OnePoint SublinePencils ErasedDirections
open scoped Classical
variable {S K L : Type*} [Fintype S] [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]

noncomputable def pathBlock (h : S → K) : Finset (OnePoint K) :=
  insert ∞ (univ.image fun x : S ↦ (↑(h x) : OnePoint K))

omit [Field K] [DecidableEq K] [Fintype K] in
theorem path_affine_mem (h : S → K) (x : K) : (↑x : OnePoint K)∈pathBlock h ↔ x∈range h := by
  simp [pathBlock,Set.mem_range]

omit [Field K] [DecidableEq K] [Fintype K] in
theorem path_pole (h : S → K) : ∞∈pathBlock h := mem_insert_self ..

theorem straight_is_block [Zero S] [One S] [NeZero (1:S)] (E : Subfield K) [Fintype E]
    (h : S → K) (inj : Function.Injective h) (st : straight E h) : pathBlock h∈design E := by
  obtain ⟨B,hB,bi,mem⟩ := affine_block E (inj.ne (NeZero.ne (1:S)).symm)
  have eq : pathBlock h=B := by
    ext p
    cases p with
    | infty => exact iff_of_true (path_pole h) bi
    | coe x => rw [path_affine_mem,mem,st 0 1 (NeZero.ne (1:S)).symm]
  exact eq ▸ hB

omit [Field K] [DecidableEq K] [Fintype K] in
theorem straight_of_image_block (F : Subfield L) [Fintype F] (h : S → K) (inj : Function.Injective h)
    (u : OnePoint K ↪ OnePoint L) (f : K ↪ L) (hi : u ∞=∞) (hf : ∀ x : K,u (↑x)=↑(f x))
    (accepted : (pathBlock h).map u∈design F) : straight F (fun i ↦ f (h i)) := by
  intro i j ne
  obtain ⟨B,hB,bi,mem⟩ := affine_block F (f.injective.ne (inj.ne ne))
  have keep (k : S) : (↑(f (h k)) : OnePoint L)∈(pathBlock h).map u :=
    hf (h k) ▸ (mem_map' u).mpr ((path_affine_mem h _).mpr (mem_range_self k))
  have eq := pencil_unique F (f.injective.ne (inj.ne ne)) accepted hB (hi ▸ (mem_map' u).mpr (path_pole h))
    (keep i) (keep j) bi ((mem _).mpr ⟨0,by simp⟩) ((mem _).mpr ⟨1,by simp⟩)
  ext y
  rw [←mem,←eq,lift_block_membership hi hf]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨h k,(path_affine_mem h _).mpr (mem_range_self _),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨k,rfl⟩ := (path_affine_mem h _).mp hx
    exact mem_range_self k

#print axioms pathBlock
#print axioms path_affine_mem
#print axioms path_pole
#print axioms straight_is_block
#print axioms straight_of_image_block
end Erdos722.TransversalGrids
