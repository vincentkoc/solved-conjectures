import Green5UnipotentOrbits

/-! # Products that exclude entire trace classes from invariant product-free sets -/

open scoped MatrixGroups
open Matrix Green5RegularTraceClasses Green5UnipotentOrbits

namespace Green5UnipotentExclusions

variable {K : Type*} [Field K]

theorem scaled (e t z : K) (he : e ^ 2 = 1) (hz : z ≠ 0) :
    IsConj (base e t he) (base e (t * z ^ 2) he) := by
  refine (conj_base_iff ..).2 ⟨z, 0, Or.inl hz, ?_⟩
  apply Subtype.ext
  simp [point, base, entry]

theorem one_forbidden (S : Set SL(2, K)) (hf : IsProductFree S) : (1:SL(2, K)) ∉ S := by
  intro h
  exact (isProductFree_iff.mp hf 1 h 1 h) (by simpa using h)

theorem center_one (h : (1:K) ^ 2 = 1) : centerPoint 1 h = (1:SL(2, K)) := by
  apply Subtype.ext
  change !![_, _;_, _] = (1:Matrix (Fin 2) (Fin 2) K)
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem positive_forbidden (h3 : (3:K) ≠ 0) (h4 : (4:K) ≠ 0) (h5 : (5:K) ≠ 0)
    (S : Set SL(2, K)) (hs : Invariant S) (hf : IsProductFree S) (t : K) :
    base 1 t (by ring) ∉ S := by
  intro hm
  have mem (x : K) (hx : x ≠ 0) : point 1 t (by ring) x 0 ∈ S :=
    hs ((conj_base_iff ..).2 ⟨x, 0, Or.inl hx, rfl⟩) hm
  apply (isProductFree_iff.mp hf _ (mem 3 h3) _ (mem 4 h4))
  suffices point 1 t (by ring) 3 0 * point 1 t (by ring) 4 0 = point 1 t (by ring) 5 0 by
    rw [this]; exact mem 5 h5
  apply Subtype.ext
  change (point (1:K) t (by ring) 3 0).1 * (point 1 t (by ring) 4 0).1 = (point 1 t (by ring) 5 0).1
  simp [point, entry]
  ring_nf

theorem opposite_product (t : K) (ht : t ≠ 0) :
    point (-1) t (by ring) 1 0 * point (-1) t (by ring) 0 (2/t) =
      point (-1) (-t) (by ring) 1 (-2/t) := by
  apply Subtype.ext
  change (point (-1:K) t (by ring) 1 0).1 * (point (-1) t (by ring) 0 (2/t)).1 =
    (point (-1) (-t) (by ring) 1 (-2/t)).1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [point, entry, ht] <;> field_simp [ht] <;> first | simp [ht] | ring

theorem opposite_forbidden (h2 : (2:K) ≠ 0) (S : Set SL(2, K)) (hs : Invariant S)
    (hf : IsProductFree S) {t : K} (ht : t ≠ 0) (hm : base (-1) t (by ring) ∈ S) :
    base (-1) (-t) (by ring) ∉ S := by
  intro ho
  have hv : point (-1) t (by ring) 0 (2/t) ∈ S :=
    hs ((conj_base_iff ..).2 ⟨0, 2/t, Or.inr (div_ne_zero h2 ht), rfl⟩) hm
  have hw : point (-1) (-t) (by ring) 1 (-2/t) ∈ S :=
    hs ((conj_base_iff ..).2 ⟨1, -2/t, Or.inl one_ne_zero, rfl⟩) ho
  apply (isProductFree_iff.mp hf _ hm _ hv)
  change point (-1) t (by ring) 1 0 * point (-1) t (by ring) 0 (2/t) ∈ S
  rwa [opposite_product t ht]

end Green5UnipotentExclusions
