import Erdos424LocalUnitPair

/-! A forward-invariant subset of a finite ring is invariant under the
translation given by commuting two affine maps with unit multipliers. -/

namespace Erdos424UnitCommutatorOrbits

variable {R : Type*} [CommRing R] [Finite R]

def affine (a x : R) : R := a*x-1

omit [CommRing R] in
theorem surj {s : Set R} {f : R → R} (h : Set.MapsTo f s s) (hf : Function.Injective f) :
    Set.SurjOn f s s := by
  let F : s → s := fun x => ⟨f x,h x.property⟩
  have hi : Function.Injective F := by
    intro x y eq
    exact Subtype.ext (hf (congrArg Subtype.val eq))
  intro x hx
  obtain ⟨y,ey⟩ := (Finite.injective_iff_surjective.mp hi) ⟨x,hx⟩
  exact ⟨y,y.property,congrArg Subtype.val ey⟩

omit [Finite R] in
theorem affine_injective {a : R} (h : IsUnit a) : Function.Injective (affine a) := by
  intro x y eq
  apply h.mul_right_inj.mp
  exact sub_left_inj.mp eq

theorem translate {s : Set R} {u v : R} (hu : IsUnit u) (hv : IsUnit v)
    (fu : Set.MapsTo (affine u) s s) (fv : Set.MapsTo (affine v) s s) :
    Set.MapsTo (fun x => x + (v-u)) s s := by
  intro x hx
  obtain ⟨y,hy,ey⟩ := surj (fv.comp fu) ((affine_injective hv).comp (affine_injective hu)) hx
  rw [← ey]
  have eq : affine v (affine u y) + (v-u) = affine u (affine v y) := by unfold affine; ring
  change affine v (affine u y) + (v-u) ∈ s
  rw [eq]
  exact fu (fv hy)

theorem multiple {s : Set R} {d : R} (h : Set.MapsTo (fun x => x+d) s s)
    (z : ℤ) : Set.MapsTo (fun x => x + z • d) s s := by
  have neg : Set.MapsTo (fun x => x-d) s s := by
    intro x hx
    obtain ⟨y,hy,ey⟩ := surj h (fun _ _ e => add_right_cancel e) hx
    simpa [← ey] using hy
  have natcase (a : R) (ha : Set.MapsTo (fun x => x+a) s s) (n : ℕ) :
      Set.MapsTo (fun x => x+n • a) s s := by
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      simpa only [succ_nsmul,add_assoc] using ha (ih hx)
  cases z with
  | ofNat n => simpa using natcase d h n
  | negSucc n =>
    have hneg : Set.MapsTo (fun x => x+(-d)) s s := by simpa [sub_eq_add_neg] using neg
    intro x hx
    have hh := natcase (-d) hneg (n+1) hx
    have eq : (Int.negSucc n) • d = (n+1) • (-d) := by simp [zsmul_eq_mul, nsmul_eq_mul, add_mul]
    simpa only [eq] using hh

end Erdos424UnitCommutatorOrbits

#print axioms Erdos424UnitCommutatorOrbits.affine
#print axioms Erdos424UnitCommutatorOrbits.surj
#print axioms Erdos424UnitCommutatorOrbits.affine_injective
#print axioms Erdos424UnitCommutatorOrbits.translate
#print axioms Erdos424UnitCommutatorOrbits.multiple
