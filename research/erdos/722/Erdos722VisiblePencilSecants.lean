import Erdos722PartialPencilBlocks

/-! Translate exactly between image blocks at infinity and equality
of the corresponding affine lines in the two fields. -/
namespace Erdos722.ErasedDirections
open Finset OnePoint SublinePencils SublineEmbeddings
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
variable {u : OnePoint K ↪ OnePoint L} {f : K ↪ L} (hi : u ∞=∞) (hf : ∀ x : K,u (↑x)=↑(f x))

include hi hf in
theorem partial_secants (d : K) (test : partialPencil E F u d) : mapsOtherDirections E F f d := by
  intro x y diff
  have ne : x≠y := fun eq ↦ diff ⟨0,by simp [eq]⟩
  obtain ⟨A,hA,ai,am⟩ := affine_block E ne
  obtain ⟨B,hB,bi,bm⟩ := affine_block F (f.injective.ne ne)
  have ax := (am x).mpr (show x∈line E x y from ⟨0,by simp⟩)
  have ay := (am y).mpr (show y∈line E x y from ⟨1,by simp⟩)
  have vis : visible E d A := ⟨x,y,ax,ay,diff⟩
  have eq := pencil_unique F (f.injective.ne ne) (test A hA ai vis) hB
    (hi ▸ (mem_map' u).mpr ai) (hf x ▸ (mem_map' u).mpr ax) (hf y ▸ (mem_map' u).mpr ay)
    bi ((bm _).mpr ⟨0,by simp⟩) ((bm _).mpr ⟨1,by simp⟩)
  ext z
  rw [←bm,←eq,lift_block_membership hi hf]
  exact exists_congr fun a ↦ and_congr_left fun _ ↦ (am a).symm

theorem block_two_finite (B : Finset (OnePoint K)) (hB : B∈design E) (bi : ∞∈B) :
    ∃ x y : K,x≠y ∧ (↑x : OnePoint K)∈B ∧ (↑y : OnePoint K)∈B := by
  classical
  have size := ((TwoPunctures.supports_of_order E.subtype B).mp hB).2
  have sc : 1<Nat.card E := Finite.one_lt_card
  have er := card_erase_of_mem bi
  obtain ⟨p,q,hp,hq,ne⟩ := one_lt_card_iff.mp (show 1<(B.erase ∞).card by omega)
  obtain ⟨pn,pm⟩ := mem_erase.mp hp
  obtain ⟨qn,qm⟩ := mem_erase.mp hq
  cases p with
  | infty => contradiction
  | coe x =>
    cases q with
    | infty => contradiction
    | coe y => exact ⟨x,y,fun e ↦ ne (congrArg (fun a : K ↦ (↑a : OnePoint K)) e),pm,qm⟩

include hi hf in
theorem secants_full_pencil (test : ∀ x y : K,x≠y → f '' line E x y=line F (f x) (f y)) :
    mapsPencil E F u ∞ := by
  intro A hA ai
  obtain ⟨x,y,ne,ax,ay⟩ := block_two_finite E A hA ai
  obtain ⟨S,hS,si,sm⟩ := affine_block E ne
  obtain ⟨B,hB,bi,bm⟩ := affine_block F (f.injective.ne ne)
  have eq := pencil_unique E ne hA hS ai ax ay si ((sm _).mpr ⟨0,by simp⟩) ((sm _).mpr ⟨1,by simp⟩)
  subst A
  have image : S.map u=B := by
    ext p
    cases p with
    | infty => exact iff_of_true (hi ▸ (mem_map' u).mpr si) bi
    | coe z =>
      rw [lift_block_membership hi hf,bm,←test x y ne]
      exact exists_congr fun a ↦ and_congr_left fun _ ↦ sm a
  exact image ▸ hB

#print axioms partial_secants
#print axioms block_two_finite
#print axioms secants_full_pencil
end Erdos722.ErasedDirections
