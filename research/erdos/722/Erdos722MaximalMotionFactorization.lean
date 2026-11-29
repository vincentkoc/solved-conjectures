import Erdos722GluedMotionCharts

/-! # Factorization of all maximal motions through the binary affine functions -/
namespace Erdos722.MaximalMotions
open Finset FourPoint
open scoped Classical
noncomputable section
variable {d : ℕ}

def interpolate (u : Option (Fin d) → Fibre) (x : Cube d) : Fibre :=
  ∑ i, bit i x • u i

theorem interpolate_mark (u : Option (Fin d) → Fibre) (j : Option (Fin d)) :
    interpolate u (mark j)=u j := by
  classical
  simp [interpolate,bit_mark,ite_smul]

theorem interpolate_affine (u : Option (Fin d) → Fibre) : Offset (cubeRule d) (interpolate u) := by
  intro x y z
  change (∑ i, bit i (x+y+z) • u i)=_
  simp only [interpolate,bit_triple,add_smul,sum_add_distrib]

theorem interpolate_unique (t : Cube d → Fibre) (ht : Offset (cubeRule d) t) :
    interpolate (fun i => t (mark i))=t := by
  let u := interpolate (fun i => t (mark i))
  have hu := interpolate_affine (fun i => t (mark i))
  exact funext (extend_marks (C:=fun x => u x=t x) (fun x y z hx hy hz => by
    change u (x+y+z)=t (x+y+z)
    exact (hu x y z).trans ((congrArg₂ (·+·) (congrArg₂ (·+·) hx hy) hz).trans (ht x y z).symm))
    (fun i => interpolate_mark _ i))

namespace Frame
variable (F : Frame d)

theorem frame_sum (v : Option (Fin d) → Fibre) (x : Cube d) :
    F.extend v x=∑ i,F.column i x (v i) := by
  have split : v=∑ i,Pi.single i (v i) := by
    funext j
    rw [Finset.sum_apply,Fintype.sum_pi_single]
  calc
    _ = F.extend (∑ i,Pi.single i (v i)) x := congrArg (fun a => F.extend a x) split
    _ = ∑ i,F.column i x (v i) := by rw [map_sum,Finset.sum_apply];rfl

/-- After changing coordinates at each site, the full motion is ordinary affine interpolation. -/
theorem frame_factor (hd : 2≤d) (v : Option (Fin d) → Fibre) (x : Cube d) :
    F.extend v x=F.gauge hd x (interpolate (fun i => (F.align hd i).symm (v i)) x) := by
  rw [F.frame_sum v x,interpolate,map_sum]
  apply sum_congr rfl
  intro i _
  rcases (show ∀ b : ZMod 2, b=0 ∨ b=1 by decide) (bit i x) with h|h
  · rw [h,zero_smul,map_zero,F.column_zero hd i h]
  · rw [h,one_smul,F.gauge_at hd i h,AddEquiv.apply_symm_apply]

theorem frame_range (hd : 2≤d) (t : Cube d → Fibre) :
    (∃ v, F.extend v=t) ↔ ∃ u, Offset (cubeRule d) u ∧ ∀ x, t x=F.gauge hd x (u x) := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,interpolate_affine _,F.frame_factor hd v⟩
  · rintro ⟨u,hu,eq⟩
    let v (i : Option (Fin d)) := F.align hd i (u (mark i))
    refine ⟨v,funext fun x => ?_⟩
    rw [F.frame_factor hd,eq]
    simp only [v,AddEquiv.symm_apply_apply,interpolate_unique u hu]

#print axioms interpolate_mark
#print axioms interpolate_affine
#print axioms interpolate_unique
#print axioms frame_sum
#print axioms frame_factor
#print axioms frame_range
end Frame
end
end Erdos722.MaximalMotions
