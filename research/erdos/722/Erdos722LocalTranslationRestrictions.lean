import Erdos722AllLatinFillings
import Erdos722LatinShiftSeparation

/-! # How a point translation acts on every individual Latin graph -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def localShift {d : ℕ} (t : Cube d → Fibre) (B : (cubeRule d).blocks) : Assignment :=
  fun j => t (siteOrder d B j).val

/-- No nonidentity motion of a chosen coordinate can be hidden by the ambient block labels. -/
theorem local_fixed {d : ℕ} (M : Matching (Cube d)) (a : AllFillings d) (t : Cube d → Fibre)
    (aut : (pointForm 1 1 t).finsetCongr.finsetCongr (fullRule d M a).blocks=(fullRule d M a).blocks)
    (B : (cubeRule d).blocks) : fixedBy (localShift t B) (a B) := by
  intro x hx
  let Q := cubeRule d
  obtain ⟨i,j,k,hB⟩ := block_triple Q B.prop
  have mem : baseQuad Q i j k∈Q.blocks := hB ▸ B.prop
  have obj : (⟨_,mem⟩ : Q.blocks)=B := Subtype.ext hB
  obtain ⟨f,hf⟩ := realize_symbols (siteOrder d B) symbols (fun r => symbols (x r))
  have coords (r) : f (siteOrder d B r).val=x r := symbols.injective (hf r)
  let R := fullRule d M a
  have graphEq (g : Cube d → Fibre) := patch_graph Q (fourRule Q M) (fullLaws d a)
    Q.isBlockDesign.1 (fourRule_compatible Q M).project i j k mem g
  have source := graphEq f
  have dest := graphEq (f+t)
  rw [obj] at source dest
  have accepted : (fullLaws d a B).accepts f := by
    change accepts (a B) (fun r => f (siteOrder d B r).val)
    simpa only [coords] using hx
  have base := source.mpr accepted
  change R.complete (i,f i) (j,f j) (k,f k)=(Q.complete i j k,f (Q.complete i j k)) at base
  have tr := completion_of_blocks R R (pointForm 1 1 t) aut (i,f i) (j,f j) (k,f k)
  rw [base] at tr
  have point (v : Cube d) (y : Fibre) : pointForm (1 : Perm (Cube d)) 1 t (v,y)=(v,y+t v) := by
    change (v,move 1 y+t v)=_;rw [move_one]
  simp only [point] at tr
  have res := dest.mp tr.symm
  change accepts (a B) (fun r => f (siteOrder d B r).val+t (siteOrder d B r).val) at res
  change accepts (a B) (fun r => x r+t (siteOrder d B r).val)
  simpa only [coords] using res

#print axioms localShift
#print axioms local_fixed
end
end Erdos722.PathTransport
