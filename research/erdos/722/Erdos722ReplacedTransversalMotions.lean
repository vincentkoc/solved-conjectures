import Erdos722SeparatingLatinCube
import Erdos722FillingEditBound
import Erdos722MaximalFillingParameters

/-! # Motions after replacing selected zero-sum transversal cubes -/
namespace Erdos722.RigidityDistance
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def plain (d : ℕ) : AllFillings d := cosets (fun _ => AddEquiv.refl Fibre) 0

def replace (S : Finset (cubeRule d).blocks) : AllFillings d :=
  fun B => if B∈S then separatingCube else plain d B

theorem changed_subset (S : Finset (cubeRule d).blocks) : changed (plain d) (replace S)⊆S := by
  intro B h
  by_contra outside
  exact (mem_changed.mp h) (by simp [replace,outside])

theorem plain_order (hd : 3≤d) :
    Nat.card (automorphisms (design d hd (plain d)))=4^(d+1) := coset_group_order hd _ _

private theorem unmove (v : Fibre) : (AddEquiv.refl Fibre).symm v=v := rfl

theorem fixed_coset (g : Gauge d) (u : BlockOffsets (cubeRule d)) (B : (cubeRule d).blocks) (v : Assignment) :
    fixedBy v (cosets g u B) ↔ sumAt g B v=0 := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := accepted_exists (cosets g u B)
    have both := (accepts_coset g u B _).mp (h x hx)
    rw [sumAt_add,(accepts_coset g u B _).mp hx] at both
    exact add_left_cancel (both.trans (add_zero _).symm)
  · intro ht x hx
    exact (accepts_coset g u B _).mpr (by rw [sumAt_add,ht,add_zero];exact (accepts_coset g u B _).mp hx)

theorem plain_fixed (B : (cubeRule d).blocks) (v : Assignment) :
    fixedBy v (plain d B) ↔ ∑ j, v j=0 := by
  simpa only [plain,sumAt,unmove] using fixed_coset (fun _ => AddEquiv.refl Fibre) 0 B v

private theorem gradient_eq (B : (cubeRule d).blocks) (t : Cube d → Fibre) :
    (∑ j, localShift t B j)=blockGradient (cubeRule d) t B := by
  simpa only [sumAt,unmove] using
    sumAt_section (fun _ => AddEquiv.refl Fibre) B t

theorem replacement_motions {hd : 3≤d} (S : Finset (cubeRule d).blocks)
    (o : Cube d) (outside : ∀ B∈S, o∉B.val) (t : Cube d → Fibre) :
    t∈motionGroup hd (replace S) ↔ Offset (cubeRule d) t ∧ ∀ B∈S,∀ x∈B.val,t x=0 := by
  let Q := cubeRule d
  rw [mem_motionGroup,preserves_iff_local]
  constructor
  · intro pres
    have plainAt (B : Q.blocks) (ho : o∈B.val) : blockGradient Q t B=0 := by
      have off : B∉S := fun h => outside B h ho
      have hb := pres B
      rw [replace,if_neg off] at hb
      exact (gradient_eq B t).symm.trans ((plain_fixed ..).mp hb)
    have affine : Offset Q t := by
      apply offset_of_anchor o t
      intro i j
      have val : transversalOffset Q (blockGradient Q t) i j o=0 := by
        unfold transversalOffset offsetAt
        split
        · exact plainAt _ (by simp)
        · rfl
      have eq := offset_gradient Q t i j o
      rw [val] at eq
      exact (show ∀ x y : Fibre, 0=x+y → y=x by decide +kernel) _ _ eq
    refine ⟨affine,?_⟩
    have gradient : blockGradient Q t=0 := by
      change t∈(blockGradient Q).ker
      rw [gradient_kernel]
      exact affine
    intro B h x hx
    have hb := pres B
    rw [replace,if_pos h] at hb
    have zero := separating_fixed ((gradient_eq B t).trans (congrFun gradient B)) hb
    let j := (siteOrder d B).symm ⟨x,hx⟩
    have co : (siteOrder d B j).val=x := congrArg Subtype.val ((siteOrder d B).apply_symm_apply ⟨x,hx⟩)
    simpa only [localShift,co,Pi.zero_apply] using congrFun zero j
  · rintro ⟨affine,vanish⟩ B
    by_cases inside : B∈S
    · have eq : localShift t B=0 := funext (fun j => vanish B inside _ (siteOrder d B j).prop)
      rw [eq]
      intro x hx
      simpa only [add_zero] using hx
    · rw [replace,if_neg inside,plain_fixed,gradient_eq]
      have g : blockGradient Q t=0 := by
        change t∈(blockGradient Q).ker
        rw [gradient_kernel]
        exact affine
      exact congrFun g B

#print axioms plain_order
#print axioms changed_subset
#print axioms replacement_motions
end
end Erdos722.RigidityDistance
