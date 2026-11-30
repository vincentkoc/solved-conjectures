import Mathlib

/-! Coset coordinates for restricting and extending the Green 57 kernels.
Only a set-theoretic section is used. -/

namespace Green57SubgroupKernelCoordinates

variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)

abbrev proj : G →+ G ⧸ H := QuotientAddGroup.mk' H

noncomputable def rep (q : G ⧸ H) : G :=
  Classical.choose (QuotientAddGroup.mk'_surjective H q)

theorem proj_rep (q : G ⧸ H) : proj H (rep H q) = q :=
  Classical.choose_spec (QuotientAddGroup.mk'_surjective H q)

theorem proj_mem {x : G} : proj H x = 0 ↔ x ∈ H :=
  QuotientAddGroup.eq_zero_iff x

noncomputable def inside (x : G) : H :=
  ⟨x - rep H (proj H x), (proj_mem H).mp (by rw [map_sub, proj_rep, sub_self])⟩

noncomputable def chart : G ≃ (G ⧸ H) × H where
  toFun x := (proj H x, inside H x)
  invFun p := rep H p.1 + p.2
  left_inv x := by change rep H _ + (x - rep H _) = x; abel
  right_inv := by
    rintro ⟨q,a⟩
    have h : proj H (a : G) = 0 := (proj_mem H).mpr a.property
    have hq : proj H (rep H q + a) = q := by rw [map_add, proj_rep, h, add_zero]
    apply Prod.ext hq
    apply Subtype.ext
    change rep H q + a - rep H (proj H (rep H q + a)) = _
    rw [hq]; abel

noncomputable def sumInside (s : G) : H :=
  ⟨s + rep H (proj H (-s)), (proj_mem H).mp (by rw [map_add, proj_rep, map_neg, add_neg_cancel])⟩

theorem sumInside_at (g : H) (z : G) :
    sumInside H ((g : G) - z) = g - inside H z := by
  apply Subtype.ext
  change (g : G) - z + rep H (proj H (-((g : G) - z))) = (g : G) - (z - rep H (proj H z))
  have h : proj H (g : G) = 0 := (proj_mem H).mpr g.property
  rw [map_neg, map_sub, h, zero_sub, neg_neg]; abel

end Green57SubgroupKernelCoordinates

#print axioms Green57SubgroupKernelCoordinates.proj
#print axioms Green57SubgroupKernelCoordinates.rep
#print axioms Green57SubgroupKernelCoordinates.proj_rep
#print axioms Green57SubgroupKernelCoordinates.proj_mem
#print axioms Green57SubgroupKernelCoordinates.inside
#print axioms Green57SubgroupKernelCoordinates.chart
#print axioms Green57SubgroupKernelCoordinates.sumInside
#print axioms Green57SubgroupKernelCoordinates.sumInside_at
