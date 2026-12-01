import Green51OddCubicOmissionWeights

/-! # the minimum intersection with a binary subspace at a fixed codimension budget -/

open scoped Pointwise

open Finset Green51FibreBalance Green51PowerSubspaceCovers
open scoped Classical

namespace Green51PowerOrbitOptima

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def pad {a : ℕ} (k : ℕ) (C : K →ₗ[F] (Fin a → F)) : K →ₗ[F] (Fin k → F) :=
  LinearMap.pi (fun i => if h : i.val<a then (LinearMap.proj (⟨i.val,h⟩ : Fin a)).comp C else 0)

theorem pad_ker {a k : ℕ} (le : a ≤ k) (C : K →ₗ[F] (Fin a → F)) : (pad k C).ker=C.ker := by
  ext x
  constructor
  · intro hx
    change C x=0
    funext i
    have eq := congrFun (show pad k C x=0 from hx) (i.castLE le)
    simpa [pad,i.isLt] using eq
  · intro hx
    change pad k C x=0
    funext i
    have zero : C x=0 := hx
    by_cases h : i.val<a <;> simp [pad,h,zero]

theorem exact_code (k : ℕ) (U : Submodule F K) (le : Module.finrank F (K ⧸ U) ≤ k) :
    ∃ C : K →ₗ[F] (Fin k → F),C.ker=U := by
  obtain ⟨C,ker⟩ := quotient_test U
  exact ⟨pad k C,(pad_ker le C).trans ker⟩

theorem candidate_rows (P : K → K) (k : ℕ) :
    ∃ n : ℕ,∃ U : Submodule F K,Module.finrank F (K ⧸ U) ≤ k ∧ (rows P U).card=n := by
  refine ⟨_,⊤,?_,rfl⟩
  have rank := Submodule.finrank_quotient_add_finrank (⊤ : Submodule F K)
  rw [finrank_top] at rank
  omega

noncomputable def bestRows (P : K → K) (k : ℕ) : ℕ := Nat.find (candidate_rows P k)

theorem best_attained (P : K → K) (k : ℕ) :
    ∃ U : Submodule F K,Module.finrank F (K ⧸ U) ≤ k ∧ (rows P U).card=bestRows P k :=
  Nat.find_spec (candidate_rows P k)

theorem best_le (P : K → K) (k : ℕ) (U : Submodule F K) (le : Module.finrank F (K ⧸ U) ≤ k) :
    bestRows P k ≤ (rows P U).card := Nat.find_min' (candidate_rows P k) ⟨U,le,rfl⟩

end Green51PowerOrbitOptima

#print axioms Green51PowerOrbitOptima.pad_ker
#print axioms Green51PowerOrbitOptima.exact_code
#print axioms Green51PowerOrbitOptima.candidate_rows
#print axioms Green51PowerOrbitOptima.best_attained
#print axioms Green51PowerOrbitOptima.best_le
