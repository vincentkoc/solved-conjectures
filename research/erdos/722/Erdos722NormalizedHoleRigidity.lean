import Erdos722SemilinearHoleMaps

/-! Recover the full projective semilinear group from binary hole incidences. -/

namespace Erdos722.HoleGeometry
open Matrix OnePoint Finset
variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2]

omit [CharP K 2] in
private theorem invert_nonzero {x : K} (hx : x ≠ 0) :
    reciprocalChart (0:K) • (↑x : OnePoint K) = ↑(x⁻¹) := by
  simpa only [sub_zero, one_div] using chart_finite hx

theorem normalized_aut {u : Equiv.Perm (OnePoint K)} (hu : preservesHoles u)
    (hi : u ∞ = ∞) (hz : u (↑(0:K)) = ↑(0:K)) (h1 : u (↑(1:K)) = ↑(1:K))
    (hsq : ∀ x : K, ∃ y, y^2=x) : ∃ e : K ≃+* K, u = fieldLift e := by
  let J : Equiv.Perm (OnePoint K) := MulAction.toPerm (reciprocalChart (0:K))
  let v := (J.trans u).trans J
  have J0 : J (↑(0:K)) = ∞ := chart_pole 0
  have Ji : J ∞ = ↑(0:K) := chart_infty 0
  have Jx (x : K) (hx : x ≠ 0) : J (↑x : OnePoint K) = ↑(x⁻¹) := invert_nonzero hx
  have vi : v ∞ = ∞ := by
    change J (u (J ∞)) = ∞
    rw [Ji,hz,J0]
  have vz : v (↑(0:K)) = ↑(0:K) := by
    change J (u (J (↑(0:K)))) = _
    rw [J0,hi,Ji]
  have vpres : preservesHoles v := preserves_trans (preserves_trans (preserves_projective _) hu) (preserves_projective _)
  let f := affineAddEquiv u hi hz hu
  let g := affineAddEquiv v vi vz vpres
  have fu (x : K) : u (↑x) = ↑(f x) := affinePart_apply u hi x
  have gv (x : K) : v (↑x) = ↑(g x) := affinePart_apply v vi x
  have f1 : f 1 = 1 := coe_eq_coe.mp ((fu 1).symm.trans h1)
  have hr (x : K) : g x⁻¹ = (f x)⁻¹ := by
    by_cases hx : x = 0
    · simp [hx]
    apply coe_eq_coe.mp
    rw [← gv]
    change J (u (J (↑(x⁻¹) : OnePoint K))) = ↑((f x)⁻¹)
    rw [Jx _ (inv_ne_zero hx), inv_inv, fu x, Jx _ ((map_ne_zero_iff f f.injective).mpr hx)]
  let e := fieldEquivOfReciprocal f g hr f1 hsq
  refine ⟨e, Equiv.ext fun x ↦ ?_⟩
  cases x with
  | infty => exact hi
  | coe x => exact fu x

/-- The incidence automorphisms are exactly fractional linear transformations
composed with field automorphisms. This includes infinite perfect binary fields. -/
theorem automorphism_iff (hsq : ∀ x : K, ∃ y, y^2=x) (u : Equiv.Perm (OnePoint K)) :
    preservesHoles u ↔ ∃ (g : GL (Fin 2) K) (e : K ≃+* K), ∀ x, u x = g • fieldLift e x := by
  constructor
  · intro hu
    obtain ⟨g,gi,g0,g1⟩ := Sublines.exists_frame (u.injective.ne (infty_ne_coe (0:K)))
      (u.injective.ne (infty_ne_coe (1:K))) (u.injective.ne (fun h ↦ zero_ne_one (coe_eq_coe.mp h)))
    let v := u.trans (MulAction.toPerm g⁻¹)
    have hv : preservesHoles v := preserves_trans hu (preserves_projective g⁻¹)
    have fix (x : OnePoint K) (h : g • x = u x) : v x = x := by
      change g⁻¹ • u x = x
      rw [← h, inv_smul_smul]
    obtain ⟨e,he⟩ := normalized_aut hv (fix _ gi) (fix _ g0) (fix _ g1) hsq
    refine ⟨g,e,fun x ↦ ?_⟩
    have hh : g⁻¹ • u x = fieldLift e x := congrArg (fun z : Equiv.Perm (OnePoint K) ↦ z x) he
    exact inv_smul_eq_iff.mp hh
  · rintro ⟨g,e,he⟩
    have h : u = (fieldLift e).trans (MulAction.toPerm g) := Equiv.ext he
    rw [h]
    exact preserves_trans (preserves_fieldLift _) (preserves_projective _)

#print axioms normalized_aut
#print axioms automorphism_iff
end Erdos722.HoleGeometry
