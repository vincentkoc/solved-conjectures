import Green57SubgroupKernelCoordinates
import FormalConjectures.GreensOpenProblems.«57»

/-! The two neighbouring inputs recover the missing quotient class, so a
single extension works for all outputs in the subgroup. -/

namespace Green57PairKernelExtensions

open Green57SubgroupKernelCoordinates

variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)

noncomputable def middle (y x : G) : H := sumInside H (y+x) - inside H x

noncomputable def liftLeft (f : H × H → ℂ) (p : G × G) : ℂ :=
  f (middle H p.1 p.2, inside H p.2)

noncomputable def liftOutside (f : H × H → ℂ) (p : G × G) : ℂ :=
  f (inside H p.1, inside H p.2)

noncomputable def liftRight (f : H × H → ℂ) (p : G × G) : ℂ :=
  f (inside H p.1, middle H p.2 p.1)

theorem lift_sum (h : H → ℂ) (p : G × G) :
    liftRight H (fun b => h (b.1 + b.2)) p = h (sumInside H (p.1+p.2)) := by
  simp [liftRight, middle, add_comm]

theorem middle_left (g : H) (x z : G) :
    middle H ((g : G)-x-z) z = g - inside H x - inside H z := by
  rw [middle, sub_add_cancel, sumInside_at]

theorem middle_right (g : H) (x z : G) :
    middle H ((g : G)-x-z) x = g - inside H x - inside H z := by
  rw [middle, show (g : G) - x - z + x = g - z by abel, sumInside_at]
  abel

theorem outside_kernel [Fintype G] (f₁ f₂ f₃ : G × G → ℂ) (g : G) :
    Green57.tripleKernel G f₁ f₂ f₃ g =
      ((Fintype.card G : ℂ) ^ 2)⁻¹ *
        ∑ x : G, ∑ z : G, f₁ (g-x-z,z) * f₂ (x,z) * f₃ (x,g-x-z) := by
  simp only [Green57.tripleKernel]
  apply congrArg (((Fintype.card G : ℂ)^2)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro x _
  let f (z : G) := f₁ (g-x-z,z) * f₂ (x,z) * f₃ (x,g-x-z)
  have swap := (Equiv.subLeft (g-x)).sum_comp f
  simpa [f, sub_sub_cancel] using swap

end Green57PairKernelExtensions

#print axioms Green57PairKernelExtensions.middle
#print axioms Green57PairKernelExtensions.liftLeft
#print axioms Green57PairKernelExtensions.liftOutside
#print axioms Green57PairKernelExtensions.liftRight
#print axioms Green57PairKernelExtensions.lift_sum
#print axioms Green57PairKernelExtensions.middle_left
#print axioms Green57PairKernelExtensions.middle_right
#print axioms Green57PairKernelExtensions.outside_kernel
