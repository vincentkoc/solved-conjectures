import Green57SubgroupBaseExtension

/-! Slice an ambient generator at fixed cosets of the two outside variables. -/

namespace Green57CosetKernelSlices

open Green57 Green57SubgroupKernelCoordinates Green57PairKernelExtensions

variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)

def left (u v : G) (f : G × G → ℂ) (p : H × H) : ℂ :=
  f ((p.1 : G)-u-v,v+p.2)

def outside (u v : G) (f : G × G → ℂ) (p : H × H) : ℂ :=
  f (u+p.1,v+p.2)

def right (u v : G) (f : G × G → ℂ) (p : H × H) : ℂ :=
  f (u+p.1,(p.2 : G)-u-v)

theorem right_sum (u v : G) (h : G → ℂ) (p : H × H) :
    right H u v (fun t => h (t.1+t.2)) p = h (((p.1+p.2 : H) : G)-v) := by
  simp only [right, AddSubgroup.coe_add]
  congr 1
  abel

theorem chart_sum [Fintype G] [Fintype H] [Fintype (G ⧸ H)] (f : G → ℂ) :
    ∑ x : G, f x = ∑ i : G ⧸ H, ∑ a : H, f (rep H i+a) := by
  have e := (chart H).symm.sum_comp f
  rw [Fintype.sum_prod_type] at e
  exact e.symm

theorem chart_sum_pair [Fintype G] [Fintype H] [Fintype (G ⧸ H)] (f : G → G → ℂ) :
    ∑ x : G, ∑ z : G, f x z =
    ∑ i : G ⧸ H, ∑ j : G ⧸ H, ∑ a : H, ∑ c : H, f (rep H i+a) (rep H j+c) := by
  rw [chart_sum H]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ a : H, ∑ j : G ⧸ H, ∑ c : H, f (rep H i+a) (rep H j+c) := by
      apply Finset.sum_congr rfl
      intro a _
      exact chart_sum H _
    _ = _ := Finset.sum_comm

theorem slice_kernel [Fintype G] [Fintype H] [Fintype (G ⧸ H)]
    (f₁ f₂ f₃ : G × G → ℂ) (g : H) :
    tripleKernel G f₁ f₂ f₃ g =
    ((Fintype.card (G ⧸ H) : ℂ)^2)⁻¹ *
      ∑ i : G ⧸ H, ∑ j : G ⧸ H,
        tripleKernel H (left H (rep H i) (rep H j) f₁)
          (outside H (rep H i) (rep H j) f₂) (right H (rep H i) (rep H j) f₃) g := by
  simp_rw [outside_kernel]
  rw [chart_sum_pair H]
  have eq := Fintype.card_congr (chart H)
  rw [Fintype.card_prod] at eq
  rw [eq, Nat.cast_mul, mul_pow, mul_inv_rev]
  simp_rw [← Finset.mul_sum]
  rw [← mul_assoc, mul_comm (((Fintype.card (G ⧸ H) : ℂ)^2)⁻¹)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  simp only [left, outside, right, AddSubgroup.coe_sub]
  rw [show (g : G) - (rep H i+a) - (rep H j+c) = (g : G)-a-c-rep H i-rep H j by abel]

end Green57CosetKernelSlices

#print axioms Green57CosetKernelSlices.left
#print axioms Green57CosetKernelSlices.outside
#print axioms Green57CosetKernelSlices.right
#print axioms Green57CosetKernelSlices.right_sum
#print axioms Green57CosetKernelSlices.chart_sum
#print axioms Green57CosetKernelSlices.chart_sum_pair
#print axioms Green57CosetKernelSlices.slice_kernel
