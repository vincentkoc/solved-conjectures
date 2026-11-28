import Erdos722LatinParameterRecovery

/-! # Independent order-four Latin fillings on every affine base block -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

abbrev AllFillings (d : ℕ) := (cubeRule d).blocks → Quasigroup

def siteOrder (d : ℕ) (B : (cubeRule d).blocks) : Symbol ≃ B.val :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,(cubeRule d).isBlockDesign.1 _ B.prop])).symm

def fullLaws (d : ℕ) (a : AllFillings d) : Laws (cubeRule d).blocks Fibre :=
  fun B => cubeLaw (siteOrder d B) symbols (a B)

def fullRule (d : ℕ) (M : Matching (Cube d)) (a : AllFillings d) :=
  patch (cubeRule d) (fourRule (cubeRule d) M) (fullLaws d a)
    (cubeRule d).isBlockDesign.1 (fourRule_compatible (cubeRule d) M).project

theorem full_compatible (d : ℕ) (M : Matching (Cube d)) (a : AllFillings d) :
    Compatible (cubeRule d) M (fullRule d M a) :=
  patch_compatible _ _ _ (fourRule_compatible ..) _ _

theorem full_recovery (d : ℕ) (M : Matching (Cube d)) (a b : AllFillings d)
    (same : (fullRule d M a).blocks=(fullRule d M b).blocks) : a=b := by
  funext B
  let Q := cubeRule d
  obtain ⟨i,j,k,hB⟩ := block_triple Q B.prop
  have m : baseQuad Q i j k∈Q.blocks := hB ▸ B.prop
  have obj : (⟨_,m⟩ : Q.blocks)=B := Subtype.ext hB
  apply cubeLaw_recovers (siteOrder d B) symbols
  intro f
  have h (v : AllFillings d) := patch_graph Q (fourRule Q M) (fullLaws d v)
    Q.isBlockDesign.1 (fourRule_compatible Q M).project i j k m f
  have x := h a
  have y := h b
  rw [obj] at x y
  change ((fullRule d M a).complete _ _ _=_) ↔ _ at x
  rw [completion_determined (fullRule d M a) (fullRule d M b) same] at x
  exact x.symm.trans y

theorem full_card (d : ℕ) : Nat.card (AllFillings d)=55296^(blockNumber (2^d)) := by
  rw [AllFillings,Nat.card_fun,latin_cube_count,Nat.card_eq_fintype_card,Fintype.card_coe,
    base_block_count (cubeRule d).isBlockDesign]
  simp only [Cube,Fintype.card_fun,ZMod.card,Fintype.card_fin,blockNumber]

#print axioms AllFillings
#print axioms siteOrder
#print axioms fullLaws
#print axioms fullRule
#print axioms full_compatible
#print axioms full_recovery
#print axioms full_card
end
end Erdos722.PathTransport
