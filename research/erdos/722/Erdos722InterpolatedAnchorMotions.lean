import Erdos722AffinePeriodCharacters
import Erdos722MinimumGroupAtEditBudget

/-! # Motions through an untouched anchor during local table interpolation -/
namespace Erdos722.EditSpectrum
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

abbrev Block (d : ℕ) := (cubeRule d).blocks

def inGauge (g : Gauge d) (B : Block d) (q : Quasigroup) : Quasigroup :=
  relabel q (fun j => symbols.permCongr (g (siteOrder d B j).val).toEquiv)

def readBlock (g : Gauge d) (B : Block d) : (Cube d → Fibre) →+ Assignment where
  toFun t j := (g (siteOrder d B j).val).symm (t (siteOrder d B j).val)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

private theorem local_coordinates (g : Gauge d) (B : Block d) (q : Quasigroup) (t : Cube d → Fibre) :
    fixedBy (localShift t B) (inGauge g B q) ↔ fixedBy (readBlock g B t) q := by
  let e (j : Symbol) := g (siteOrder d B j).val
  let push (x : Assignment) (j : Symbol) := e j (x j)
  have acceptance (x : Assignment) : accepts (inGauge g B q) (push x) ↔ accepts q x := by
    simpa only [inGauge,push,e,accepts,Equiv.permCongr_apply,Equiv.symm_apply_apply,
      AddEquiv.toEquiv_eq_coe,AddEquiv.coe_toEquiv] using
      graph_relabel q (fun j => symbols.permCongr (e j).toEquiv) (fun j => symbols (x j))
  have back (x : Assignment) : push (fun j => (e j).symm (x j))=x :=
    funext fun j => (e j).apply_symm_apply _
  have add (x : Assignment) : push (x+readBlock g B t)=push x+localShift t B := by
    funext j
    exact (map_add (e j) _ _).trans (congrArg (e j (x j)+·) ((e j).apply_symm_apply _))
  constructor
  · intro h x hx
    apply (acceptance _).mp
    rw [add]
    exact h _ ((acceptance x).mpr hx)
  · intro h y hy
    let x (j : Symbol) := (e j).symm (y j)
    have same : push x=y := back y
    have ok := (acceptance x).mp (same.symm ▸ hy)
    have shifted := (acceptance _).mpr (h _ ok)
    rwa [add,same] at shifted

/-- Replace precisely the designated local rules, leaving their offsets arbitrary outside. -/
def interpolate (g : Gauge d) (u : BlockOffsets (cubeRule d)) (S : Finset (Block d))
    (q : AllFillings d) : AllFillings d := fun B => if B∈S then inGauge g B (q B) else cosets g u B

theorem changed_interpolate (g : Gauge d) (u : BlockOffsets (cubeRule d)) (S : Finset (Block d))
    (q : AllFillings d) : changed (cosets g u) (interpolate g u S q)⊆S := by
  intro B mem
  by_contra out
  exact (mem_changed.mp mem) (by simp [interpolate,out])

theorem interpolated_motions {hd : 3≤d} (g : Gauge d) (u : BlockOffsets (cubeRule d)) (S : Finset (Block d))
    (o : Cube d) (clear : ∀ B∈S,o∉B.val) (q : AllFillings d) (t : Cube d → Fibre) :
    t∈motionGroup hd (interpolate g u S q) ↔
      t∈motionGroup hd (cosets g u) ∧ ∀ B∈S,fixedBy (readBlock g B t) (q B) := by
  let Q := cubeRule d
  let f (x : Cube d) := (g x).symm (t x)
  rw [mem_motionGroup,preserves_iff_local]
  constructor
  · intro all
    have anchor (B : Q.blocks) (ho : o∈B.val) : blockGradient Q f B=0 := by
      have out : B∉S := fun h => clear B h ho
      have hb := all B
      rw [interpolate,if_neg out,fixed_coset,sumAt_section] at hb
      exact hb
    have affine : Offset Q f := by
      apply offset_of_anchor o f
      intro i j
      have v : transversalOffset Q (blockGradient Q f) i j o=0 := by
        unfold transversalOffset offsetAt
        split
        · exact anchor _ (by simp)
        · rfl
      have eq := offset_gradient Q f i j o
      rw [v] at eq
      exact (show ∀ x y : Fibre,0=x+y → y=x by decide +kernel) _ _ eq
    refine ⟨(mem_motionGroup ..).mpr ((coset_motions ..).mpr ⟨f,affine,fun x => ((g x).apply_symm_apply (t x)).symm⟩),?_⟩
    intro B hB
    have loc := all B
    rwa [interpolate,if_pos hB,local_coordinates] at loc
  · rintro ⟨original,inside⟩ B
    by_cases mem : B∈S
    · rw [interpolate,if_pos mem,local_coordinates]
      exact inside B mem
    · rw [interpolate,if_neg mem]
      exact (preserves_iff_local ..).mp ((mem_motionGroup ..).mp original) B

theorem read_sum_zero {hd : 3≤d} {g : Gauge d} {u : BlockOffsets (cubeRule d)} {t : Cube d → Fibre}
    (h : t∈motionGroup hd (cosets g u)) (B : Block d) : ∑ j, readBlock g B t j=0 :=
  (fixed_coset g u B _).mp ((preserves_iff_local ..).mp ((mem_motionGroup ..).mp h) B)

#print axioms interpolated_motions
#print axioms read_sum_zero
end
end Erdos722.EditSpectrum
