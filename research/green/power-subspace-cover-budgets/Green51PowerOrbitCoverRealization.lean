import Green51AnchoredTraceRealization
import Green51CubicCoverRankBudget

/-! # covering by one more graph than the codimension of any avoiding subspace -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PunctureUnions
open scoped Classical Pointwise

namespace Green51PowerSubspaceCovers

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

def Covers (u b z : I → K) (e : ℕ) : Prop := ∀ p : K×K,p.1≠0 →
    ∃ i,p∈graph (polynomial (u i) (b i) (z i) e)+graph (polynomial (u i) (b i) (z i) e)

theorem cover_iff {m : ℕ} (dim : Module.finrank F K=m) (odd : Odd m)
    (u b z : I → K) (nu : ∀ i,u i≠0) (e : ℕ) :
    Covers u b z (e+2) ↔ ∀ h : K,h≠0 → h^degree e∉cancellationSpace (reciprocalMap u b) (rightMap u 0 0) := by
  classical
  have test := odd_cancel_iff dim odd u b z nu e
  constructor
  · intro cov h nh ins
    obtain ⟨p,np,miss⟩ := test.mpr ⟨h,nh,ins⟩
    obtain ⟨i,hit⟩ := cov p np
    exact miss i hit
  · intro clean p np
    by_contra! miss
    obtain ⟨h,nh,ins⟩ := test.mp ⟨p,np,miss⟩
    exact clean h nh ins

theorem quotient_test (U : Submodule F K) :
    ∃ C : K →ₗ[F] (Fin (Module.finrank F (K ⧸ U)) → F),C.ker=U := by
  let E := (Module.finBasis F (K ⧸ U)).equivFun
  refine ⟨E.toLinearMap.comp U.mkQ,?_⟩
  ext x
  change E (U.mkQ x)=0 ↔ x∈U
  rw [map_eq_zero_iff E E.injective]
  exact Submodule.Quotient.mk_eq_zero _

theorem realize_avoiding {m : ℕ} (dim : Module.finrank F K=m) (odd : Odd m) (e : ℕ) (U : Submodule F K)
    (miss : ∀ h : K,h≠0 → h^degree e∉U) :
    ∃ b : Option (Fin (Module.finrank F (K ⧸ U))) → K,Covers (fun _ => 1) b 0 (e+2) := by
  obtain ⟨C,ker⟩ := quotient_test U
  refine ⟨anchored C,(cover_iff dim odd _ _ _ (fun _ => one_ne_zero) e).mpr ?_⟩
  rw [every_kernel,ker]
  exact miss

end Green51PowerSubspaceCovers

#print axioms Green51PowerSubspaceCovers.cover_iff
#print axioms Green51PowerSubspaceCovers.quotient_test
#print axioms Green51PowerSubspaceCovers.realize_avoiding
