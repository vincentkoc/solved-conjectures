import Erdos722BarycentricFibreCoordinates
import Erdos722UnrestrictedPathIsomorphismCount

/-! # Extending agreement from the faces of a binary affine basis -/
namespace Erdos722.MaximalMotions
open Finset FourPoint PathTransport
open scoped Classical
noncomputable section
variable {d : ℕ}

private theorem cube_double (x : Cube d) : x+x=0 := funext fun j => CharTwo.add_self_eq_zero (x j)

def TripleClosed (C : Cube d → Prop) := ∀ x y z, C x → C y → C z → C (x+y+z)

theorem extend_marks {C : Cube d → Prop} (law : TripleClosed C)
    (start : ∀ i, C (mark i)) : ∀ x, C x :=
  basis_agreement C law fun x hx => by obtain ⟨i,rfl⟩ := marks_cover x hx; exact start i

/-- Folding one basis vertex onto another fixes the entire opposite face. -/
theorem opposite_face {i j : Option (Fin d)} (ij : i≠j) {C : Cube d → Prop}
    (law : TripleClosed C) (others : ∀ h, i≠h → C (mark h)) :
    ∀ x, bit i x=0 → C x := by
  let v := mark i+mark j
  let r (x : Cube d) := x + bit i x • v
  have add (x y z : Cube d) : r (x+y+z)=r x+r y+r z := by
    dsimp only [r]
    rw [bit_triple,add_smul,add_smul]
    ac_rfl
  have all := extend_marks (C:=fun x => C (r x))
    (fun x y z hx hy hz => by change C (r (x+y+z)); rw [add]; exact law _ _ _ hx hy hz) (by
      intro k
      by_cases same : i=k
      · subst k
        have eq : r (mark i)=mark j := by
          simp only [r,v,bit_mark,ite_true,one_smul,← add_assoc,cube_double,zero_add]
        change C (r (mark i))
        rw [eq]
        exact others j ij
      · simpa only [r,bit_mark,if_neg same,zero_smul,add_zero] using others k same)
  intro x hx
  simpa only [r,hx,zero_smul,add_zero] using all x

/-- One additional point off that face forces agreement throughout the cube. -/
theorem from_active {i j : Option (Fin d)} (ij : i≠j) {C : Cube d → Prop}
    (law : TripleClosed C) (others : ∀ h, i≠h → C (mark h)) {x : Cube d}
    (active : bit i x=1) (hx : C x) : ∀ y, C y := by
  have face := opposite_face ij law others
  have hz : bit i (mark j)=0 := by rw [bit_mark,if_neg ij]
  have extra : bit i (x+mark j+mark i)=0 := by rw [bit_triple,active,hz,bit_mark,if_pos rfl]; decide
  have complete := law x (mark j) (x+mark j+mark i) hx (others _ ij) (face _ extra)
  have sum : x+mark j+(x+mark j+mark i)=mark i := by
    rw [← add_assoc,cube_double,zero_add]
  rw [sum] at complete
  exact extend_marks law fun h => by by_cases e : i=h; exact e ▸ complete; exact others _ e

/-- A ternary-closed agreement extends across the overlap of two distinct charts. -/
theorem propagate_overlap {i j k : Option (Fin d)} (ik : i≠k) (jk : j≠k)
    {C : Cube d → Prop} (law : TripleClosed C)
    (off : ∀ z, bit i z=0 → bit j z=0 → C z) {x y : Cube d}
    (ix : bit i x=1) (jx : bit j x=1) (iy : bit i y=1) (jy : bit j y=1) (hx : C x) : C y := by
  let z := mark k
  have iz : bit i z=0 := by rw [show z=mark k from rfl,bit_mark,if_neg ik]
  have jz : bit j z=0 := by rw [show z=mark k from rfl,bit_mark,if_neg jk]
  have it : bit i (x+z+y)=0 := by rw [bit_triple,ix,iz,iy]; decide
  have jt : bit j (x+z+y)=0 := by rw [bit_triple,jx,jz,jy]; decide
  have h := law x z (x+z+y) hx (off _ iz jz) (off _ it jt)
  rwa [← add_assoc,cube_double,zero_add] at h

#print axioms opposite_face
#print axioms from_active
#print axioms propagate_overlap
end
end Erdos722.MaximalMotions
