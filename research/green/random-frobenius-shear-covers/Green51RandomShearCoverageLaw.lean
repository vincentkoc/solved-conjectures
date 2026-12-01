import Green51FrobeniusCriticalProbability

/-! # exact finite coverage probability for uniformly chosen shear coefficients -/

open scoped Pointwise

open Finset Green51FibreBalance Green51FrobeniusCubicOrbit Green51PowerSubspaceCovers Green51QuarticGraphs
open scoped Classical BigOperators

namespace Green51RandomFrobeniusShears

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]

theorem orbit_membership (x : K) (j : ℕ) :
    x∈Green51PowerOrbitOptima.orbit K j ↔ ∃ h : K,h≠0 ∧ h^j=x := by
  change x∈(univ : Finset Kˣ).image (fun h : Kˣ => h.val^j) ↔ _
  constructor
  · intro hx
    have witness : ∃ h : Kˣ,h∈(univ : Finset Kˣ) ∧ h.val^j=x := Finset.mem_image.mp hx
    obtain ⟨h,_,eq⟩ := witness
    exact ⟨h.val,h.ne_zero,eq⟩
  · rintro ⟨h,nh,eq⟩
    exact mem_image.mpr ⟨Units.mk0 h nh,mem_univ _,eq⟩

variable [DecidableEq K]

theorem original_covers {m : ℕ} (dim : Module.finrank F K=m) (hm : 2 ≤ m) (odd : Odd m)
    (u b z : I → K) (nu : ∀ i,u i≠0) (e : ℕ) : Covers u b z e ↔
    b∈clean u (rightMap u 0 0).range (Green51PowerOrbitOptima.orbit K (2^(e+m)-3)) := by
  have card : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  let j := e+m-2
  have eq : j+2=e+m := by dsimp [j];omega
  have h := cover_iff dim odd u b z nu j
  unfold Covers degree at h
  simp_rw [eq,periodic m e card] at h
  rw [show Covers u b z e ↔ _ from h]
  simp only [clean,mem_filter,mem_univ,true_and,orbit_membership]
  constructor
  · intro miss x hx
    obtain ⟨v,nv,rfl⟩ := hx
    exact miss v nv
  · intro miss v nv
    exact miss _ ⟨v,nv,rfl⟩

theorem original_probability {m : ℕ} (dim : Module.finrank F K=m) (hm : 2 ≤ m) (odd : Odd m)
    (u z : I → K) (nu : ∀ i,u i≠0) (e : ℕ) :
    (((univ.filter (fun b : I → K => Covers u b z e)).card:ℕ):ℚ)/Fintype.card (I → K)=
      ∑ D∈(Green51PowerOrbitOptima.orbit K (2^(e+m)-3)).powerset,(-1:ℚ)^D.card *
        (2:ℚ)^(-(Module.finrank F (Submodule.span F (D:Set K))*Module.finrank F ((I → F) ⧸ (rightMap u 0 0).range) : ℕ) : ℤ) := by
  classical
  have eq : univ.filter (fun b : I → K => Covers u b z e)=
      clean u (rightMap u 0 0).range (Green51PowerOrbitOptima.orbit K (2^(e+m)-3)) := by
    ext b
    rw [mem_filter]
    simpa only [mem_univ,true_and] using original_covers dim hm odd u b z nu e
  rw [eq]
  exact critical_sum u nu _ _

end Green51RandomFrobeniusShears

#print axioms Green51RandomFrobeniusShears.orbit_membership
#print axioms Green51RandomFrobeniusShears.original_covers
#print axioms Green51RandomFrobeniusShears.original_probability
