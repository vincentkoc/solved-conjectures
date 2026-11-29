import Erdos722OneShearEdit
import Erdos722OrderedQuotientFrames
import Erdos722ScalarKernelSites

/-! # Distinct base blocks give distinct one-edit index-four point subgroups -/
namespace Erdos722.IndexFourMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum IndexTwoMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem shear_cuts_injective (hd : 3≤d) (g : Gauge d) :
    Function.Injective (fun B : Block d => jointCut g (blockPair B)) := by
  intro B C eq
  have both (v : Datum d) := equal_kernel g eq v
  have transfer (z : Scalars d) : scalarRead B z=0 ↔ scalarRead C z=0 := by
    rw [←probe_zero,←probe_zero]
    change (blockPair B (liftScalar (1,0) z),blockPair B (liftScalar (0,1) z))=0 ↔
      (blockPair C (liftScalar (1,0) z),blockPair C (liftScalar (0,1) z))=0
    change (_,_)=(0,0) ↔ (_,_)=(0,0)
    simp only [Prod.mk.injEq,both]
  apply Subtype.ext
  ext x
  rw [←kernel_reads_site hd,←kernel_reads_site hd]
  exact forall_congr' fun z => by rw [transfer]

def blockCuts (g : Gauge d) := (univ : Finset (Block d)).image fun B => jointCut g (blockPair B)

theorem block_cuts_card (hd : 3≤d) (g : Gauge d) :
    (blockCuts g).card=(2^d).choose 3/4 := by
  rw [blockCuts,card_image_of_injective _ (shear_cuts_injective hd g),card_univ,Fintype.card_coe,
    base_block_count (cubeRule d).isBlockDesign]
  simp [Cube]

theorem block_cuts_triples (hd : 3≤d) (g : Gauge d) :
    4*(blockCuts g).card=(2^d).choose 3 := by
  rw [blockCuts,card_image_of_injective _ (shear_cuts_injective hd g),card_univ,Fintype.card_coe]
  simpa [Cube,mul_comm] using (triple_incidence_count (cubeRule d).isBlockDesign)

#print axioms shear_cuts_injective
#print axioms block_cuts_card
#print axioms block_cuts_triples
end
end Erdos722.IndexFourMotions
