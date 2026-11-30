import Green57PairKernelExtensions

/-! The normalization cancels the two independent coset multiplicities. -/

namespace Green57SubgroupFibreAverages

open Green57SubgroupKernelCoordinates Green57PairKernelExtensions

variable {G : Type*} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) [Fintype H]

theorem sum_inside [Fintype (G ⧸ H)] (f : H → ℂ) :
    ∑ x : G, f (inside H x) = (Fintype.card (G ⧸ H) : ℂ) * ∑ x : H, f x := by
  calc
    _ = ∑ p : (G ⧸ H) × H, f p.2 := (chart H).sum_comp (fun p => f p.2)
    _ = _ := by simp [Fintype.sum_prod_type]

theorem avg_inside (f : H → H → ℂ) :
    ((Fintype.card G : ℂ)^2)⁻¹ * (∑ x : G, ∑ z : G, f (inside H x) (inside H z)) =
    ((Fintype.card H : ℂ)^2)⁻¹ * (∑ a : H, ∑ c : H, f a c) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  have eq := Fintype.card_congr (chart H)
  rw [Fintype.card_prod] at eq
  rw [eq, Nat.cast_mul]
  simp_rw [sum_inside H]
  rw [← Finset.mul_sum]
  have unit : (Fintype.card (G ⧸ H) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  exact sum_inside H (fun a => ∑ c : H, f a c)

theorem restricted_lift [DecidableEq G] [DecidableEq H] (f₁ f₂ f₃ : H × H → ℂ) (g : H) :
    Green57.tripleKernel G (liftLeft H f₁) (liftOutside H f₂) (liftRight H f₃) g =
      Green57.tripleKernel H f₁ f₂ f₃ g := by
  rw [outside_kernel, outside_kernel]
  simp only [liftLeft, liftOutside, liftRight, middle_left, middle_right]
  exact avg_inside H (fun x z => f₁ (g-x-z,z) * f₂ (x,z) * f₃ (x,g-x-z))

end Green57SubgroupFibreAverages

#print axioms Green57SubgroupFibreAverages.sum_inside
#print axioms Green57SubgroupFibreAverages.avg_inside
#print axioms Green57SubgroupFibreAverages.restricted_lift
