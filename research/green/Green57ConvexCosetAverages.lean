import Green57CosetKernelSlices

/-! Convex averaging on the two independent quotient coordinates. -/

namespace Green57ConvexCosetAverages

open Green57 Green57CosetKernelSlices Green57SubgroupKernelCoordinates

variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)

theorem average_mem {Q : Type*} [Fintype Q] [Nonempty Q] {S : Set (H → ℂ)}
    (hS : Convex ℝ S) (f : Q → Q → H → ℂ) (hf : ∀ i j, f i j ∈ S) :
    (fun g => ((Fintype.card Q : ℂ)^2)⁻¹ * ∑ i, ∑ j, f i j g) ∈ S := by
  classical
  let w : (Q × Q) → ℝ := fun _ => ((Fintype.card Q : ℝ)^2)⁻¹
  let v : (Q × Q) → H → ℂ := fun p => f p.1 p.2
  have h := hS.sum_mem (t := Finset.univ) (w := w) (z := v)
    (fun _ _ => by dsimp [w]; positivity) (by
      have hn : (Fintype.card Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp [w, Fintype.card_prod, pow_two]
      field_simp) (fun p _ => hf p.1 p.2)
  convert h using 1
  ext g
  simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, w, v,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]

end Green57ConvexCosetAverages

#print axioms Green57ConvexCosetAverages.average_mem
