import Green57ConvexCosetAverages

/-! Restriction takes every ambient generator into the corresponding subgroup body. -/

namespace Green57RestrictedKernelBodies

open Green57 Green57CosetKernelSlices Green57ConvexCosetAverages Green57SubgroupKernelCoordinates

variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)

def restrict : (G → ℂ) →ₗ[ℝ] (H → ℂ) where
  toFun f g := f g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]

theorem base_mem {φ : G → ℂ} (hp : φ ∈ baseΦ G) : restrict H φ ∈ Φ H := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := hp
  change (fun g : H => tripleKernel G a b c g) ∈ _
  simp_rw [slice_kernel H a b c]
  apply average_mem H (convex_convexHull ℝ _)
  intro i j
  apply subset_convexHull
  exact ⟨_, _, _, fun p => ha _, fun p => hb _, fun p => hc _, rfl⟩

theorem restricted_mem {φ : G → ℂ} (hp : φ ∈ baseΦ' G) : restrict H φ ∈ Φ' H := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  obtain ⟨a,b,h,ha,hb,hh,rfl⟩ := hp
  change (fun g : H => tripleKernel G a b (fun p => h (p.1+p.2)) g) ∈ _
  simp_rw [slice_kernel H a b (fun p => h (p.1+p.2))]
  apply average_mem H (convex_convexHull ℝ _)
  intro i j
  apply subset_convexHull
  refine ⟨left H (rep H i) (rep H j) a, outside H (rep H i) (rep H j) b, (fun s : H => h ((s : G)-rep H j)), fun p => ha _, fun p => hb _,
    fun s => hh _, ?_⟩
  have eq := funext (right_sum H (rep H i) (rep H j) h)
  rw [eq]

omit [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] in
theorem image_hull {s : Set (G → ℂ)} {t : Set (H → ℂ)}
    (within : ∀ f ∈ s, restrict H f ∈ convexHull ℝ t)
    (onto : ∀ f ∈ t, ∃ u ∈ s, ∀ g : H, u g = f g) :
    restrict H '' convexHull ℝ s = convexHull ℝ t := by
  rw [LinearMap.image_convexHull]
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨f,hf,rfl⟩
    exact within f hf
  · apply convexHull_mono
    intro f hf
    obtain ⟨u,hu,e⟩ := onto f hf
    exact ⟨u,hu,funext e⟩

theorem image_full : restrict H '' Φ G = Φ H :=
  image_hull H (fun _ => base_mem H) (fun _ => Green57SubgroupBaseExtension.extend_base H)

theorem image_restricted : restrict H '' Φ' G = Φ' H :=
  image_hull H (fun _ => restricted_mem H) (fun _ => Green57SubgroupBaseExtension.extend_restricted H)

end Green57RestrictedKernelBodies

#print axioms Green57RestrictedKernelBodies.restrict
#print axioms Green57RestrictedKernelBodies.base_mem
#print axioms Green57RestrictedKernelBodies.restricted_mem
#print axioms Green57RestrictedKernelBodies.image_hull
#print axioms Green57RestrictedKernelBodies.image_full
#print axioms Green57RestrictedKernelBodies.image_restricted
