import Green57RestrictedKernelBodies

/-! The original kernels, both convex bodies, and the functional are invariant
under transport by an additive equivalence. -/

namespace Green57EquivariantKernelImages

open Green57 Green57PairKernelExtensions

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)

def pull : (B → ℂ) →ₗ[ℝ] (A → ℂ) where
  toFun f a := f (e a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pair (f : B × B → ℂ) (p : A × A) : ℂ := f (e p.1, e p.2)

variable [Fintype A] [Fintype B]

theorem kernel (a b c : B × B → ℂ) (g : A) :
    tripleKernel B a b c (e g) = tripleKernel A (pair e a) (pair e b) (pair e c) g := by
  rw [outside_kernel, outside_kernel, Fintype.card_congr e.toEquiv]
  congr 1
  rw [← e.toEquiv.sum_comp (fun x => ∑ z, a (e g-x-z,z) * b (x,z) * c (x,e g-x-z))]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ z, a (e g-e x-z,z) * b (e x,z) * c (e x,e g-e x-z)) = _
  rw [← e.toEquiv.sum_comp (fun z => a (e g-e x-z,z) * b (e x,z) * c (e x,e g-e x-z))]
  simp [pair, map_sub]

theorem base {f : B → ℂ} (h : f ∈ baseΦ B) : pull e f ∈ baseΦ A := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := h
  exact ⟨pair e a,pair e b,pair e c,fun p => ha _,fun p => hb _,fun p => hc _,funext (kernel e a b c)⟩

theorem restricted {f : B → ℂ} (h : f ∈ baseΦ' B) : pull e f ∈ baseΦ' A := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := h
  refine ⟨pair e a,pair e b,c ∘ e,fun p => ha _,fun p => hb _,fun x => hc _,?_⟩
  funext g
  change tripleKernel B a b (fun p => c (p.1+p.2)) (e g) = _
  rw [kernel e]
  congr 1
  funext p
  simp [pair, Function.comp_def]

omit [Fintype A] [Fintype B] in
theorem image_base {s : Set (A → ℂ)} {t : Set (B → ℂ)}
    (fwd : ∀ f ∈ t, pull e f ∈ s) (bwd : ∀ f ∈ s, pull e.symm f ∈ t) :
    pull e '' t = s := by
  apply Set.Subset.antisymm (Set.image_subset_iff.mpr fwd)
  intro f hf
  exact ⟨_, bwd f hf, by ext g; simp [pull]⟩

theorem full_image : pull e '' Φ B = Φ A := by
  unfold Φ
  rw [LinearMap.image_convexHull, image_base e (fun _ => base e) (fun _ => base e.symm)]

theorem restricted_image : pull e '' Φ' B = Φ' A := by
  unfold Φ'
  rw [LinearMap.image_convexHull, image_base e (fun _ => restricted e) (fun _ => restricted e.symm)]

theorem support (a : A → ℂ) (S : Set (B → ℂ)) :
    supportFn B (a ∘ e.symm) S = supportFn A a (pull e '' S) := by
  unfold supportFn
  rw [Set.image_image]
  congr 1
  apply congrArg (fun f : (B → ℂ) → ℝ => f '' S)
  funext f
  unfold functional
  apply congrArg Complex.re
  simpa [pull] using (e.symm.toEquiv.sum_comp (fun x : A => a x * f (e x)))

end Green57EquivariantKernelImages

#print axioms Green57EquivariantKernelImages.pull
#print axioms Green57EquivariantKernelImages.pair
#print axioms Green57EquivariantKernelImages.kernel
#print axioms Green57EquivariantKernelImages.base
#print axioms Green57EquivariantKernelImages.restricted
#print axioms Green57EquivariantKernelImages.image_base
#print axioms Green57EquivariantKernelImages.full_image
#print axioms Green57EquivariantKernelImages.restricted_image
#print axioms Green57EquivariantKernelImages.support
