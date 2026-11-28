import Erdos722FullFillingBurnside
import Erdos722LatinFixedDirections

/-! # A product formula for the fixed fillings of any base matching -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

private theorem same_table {q r : Quasigroup} (h : ∀ x, graph q x → graph r x) : r=q := by
  apply Subtype.ext
  funext a b c
  exact h ![a,b,c,q.val a b c] rfl

private theorem translated_eq {d : ℕ} (a : AllFillings d) (t : Cube d → Fibre)
    (localLaw : ∀ B, fixedBy (localShift t B) (a B)) : translateFill a t=a := by
  funext B
  let f (j : Symbol) := (symbols.symm.trans (Equiv.addRight (localShift t B j))).trans symbols
  apply Eq.symm
  apply same_table
  intro x hx
  change graph (relabel (a B) f) x at hx
  let y (j : Symbol) := (f j).symm (x j)
  have back (j) : f j (y j)=x j := (f j).apply_symm_apply _
  have src : graph (a B) y :=
    (graph_relabel (a B) f y).mp (by simpa only [back] using hx)
  let z (j : Symbol) := symbols.symm (y j)
  have accepted : accepts (a B) z := by simpa only [accepts,z,Equiv.apply_symm_apply] using src
  have dest := localLaw B z accepted
  have atSymbol (j : Symbol) : symbols ((z+localShift t B) j)=x j := back j
  simpa only [accepts,atSymbol] using dest

theorem preserves_iff_local {d : ℕ} (M : Matching (Cube d)) (a : AllFillings d) (t : Cube d → Fibre) :
    Preserves M t a ↔ ∀ B, fixedBy (localShift t B) (a B) := by
  refine ⟨fun h B => local_fixed M a t h B,fun h => ?_⟩
  unfold Preserves
  exact (translated_blocks M a t).trans (congrArg (fun v => (fullRule d M v).blocks) (translated_eq a t h))

/-- The local invariance tests are independent across base blocks for every matching. -/
theorem fixed_count_product {d : ℕ} (M : Matching (Cube d)) (t : Cube d → Fibre) :
    fixedCount M t=∏ B : (cubeRule d).blocks, Nat.card {q // fixedBy (localShift t B) q} := by
  let e : {a // Preserves M t a} ≃ (∀ B : (cubeRule d).blocks, {q // fixedBy (localShift t B) q}) :=
    { toFun := fun a B => ⟨a.val B,(preserves_iff_local M a.val t).mp a.prop B⟩
      invFun := fun f => ⟨fun B => (f B).val,(preserves_iff_local M _ t).mpr (fun B => (f B).prop)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [fixedCount,Nat.card_congr e,Nat.card_pi]

#print axioms preserves_iff_local
#print axioms fixed_count_product
end
end Erdos722.PathTransport
