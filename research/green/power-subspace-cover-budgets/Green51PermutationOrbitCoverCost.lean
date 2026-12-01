import Green51FrobeniusCriticalExponent

/-! # the exact graph count when the power map permutes the nonzero field -/

open scoped Pointwise

open Green51FibreBalance Green51FrobeniusCubicOrbit
open scoped Classical

namespace Green51PowerSubspaceCovers

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [DecidableEq K]

theorem avoiding_all {U : Submodule F K} {j : ℕ}
    (covers : ∀ x : K,x≠0 → ∃ h : K,h≠0 ∧ h^j=x) :
    (∀ h : K,h≠0 → h^j∉U) ↔ U=⊥ := by
  constructor
  · intro avoid
    apply bot_unique
    intro x ins
    by_contra nx
    have nz : x≠0 := fun eq => nx (eq ▸ Submodule.zero_mem _)
    obtain ⟨h,nh,eq⟩ := covers x nz
    exact avoid h nh (eq ▸ ins)
  · rintro rfl h nh
    simpa using pow_ne_zero j nh

theorem permutation_budget {m : ℕ} (dim : Module.finrank F K=m) (odd : Odd m) (k e : ℕ)
    (perm : ∀ x : K,x≠0 → ∃ h : K,h≠0 ∧ h^degree e=x) :
    attainable K k (e+2) ↔ m ≤ k := by
  rw [exact_budget dim odd]
  have qdim : Module.finrank F (K ⧸ (⊥ : Submodule F K))=m := by
    simpa [dim] using Submodule.finrank_quotient_add_finrank (⊥ : Submodule F K)
  constructor
  · rintro ⟨U,cap,avoid⟩
    rwa [(avoiding_all perm).mp avoid,qdim] at cap
  · intro cap
    exact ⟨⊥,qdim ▸ cap,(avoiding_all perm).mpr rfl⟩

theorem fourth_power {m : ℕ} (dim : Module.finrank F K=m) (odd : Odd m) (k : ℕ) :
    attainable K k 2 ↔ m ≤ k := by
  apply permutation_budget dim odd k 0
  intro x hx
  exact ⟨x,hx,by rw [show degree 0=1 by decide,pow_one]⟩

end Green51PowerSubspaceCovers

#print axioms Green51PowerSubspaceCovers.avoiding_all
#print axioms Green51PowerSubspaceCovers.permutation_budget
#print axioms Green51PowerSubspaceCovers.fourth_power
