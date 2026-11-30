import Green51HigherCircuitGirth
import Green51DensityRankTransfer

/-! # A linear subspace in the original binary sumset -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51NearThreshold Green51Hyperplane
open scoped BigOperators Classical Pointwise
namespace Green51HigherCircuitCovers

theorem kernel_above (k s n : ℕ) (hk : 2≤ k)
    (rank : (k+1)*n+overhead k<(2*k+1)*(2*(s+1)+1))
    (A : Finset (𝔽₂ n)) (large : threshold (2*s)<(A.dens:ℝ)) :
    ∃ f : (𝔽₂ n) →ₗ[F] (Fin k → F),∀ x∈f.ker,x∈A+A := by
  classical
  let D := (A+A)ᶜ
  have short := Green51GirthFrame.girth_of_density A s large
  obtain ⟨f,nz⟩ := rank_bound D (2*(s+1)+1) k (by omega) hk (by simpa [𝔽₂,𝔽] using rank) short
  exact ⟨f,fun x hx => by
    by_contra absent
    exact nz x (by simpa [D] using absent) (LinearMap.mem_ker.mp hx)⟩

theorem guaranteed_above (k s n : ℕ) (hk : 2≤ k)
    (rank : (k+1)*n+overhead k<(2*k+1)*(2*(s+1)+1)) {α : ℝ} (hα : α≤1) (low : threshold (2*s)<α) :
    n-k≤ Green51.guaranteedMaxCosetDim n α := by
  classical
  unfold Green51.guaranteedMaxCosetDim
  apply le_csInf
  · exact ⟨_,univ,by simpa using hα,rfl⟩
  · rintro _ ⟨A,ha,rfl⟩
    obtain ⟨f,sub⟩ := kernel_above k s n hk rank A (low.trans_le ha)
    have equal := f.finrank_range_add_finrank_ker
    have range : Module.finrank F f.range≤ k := by simpa using Submodule.finrank_le f.range
    have ambient : Module.finrank F (𝔽₂ n)=n := by simp [𝔽₂,𝔽]
    rw [ambient] at equal
    apply (show n-k≤ Module.finrank F f.ker by omega).trans
    apply le_csSup
    · refine ⟨n,?_⟩
      rintro _ ⟨S,_,rfl⟩
      exact (Submodule.finrank_le S.direction).trans_eq ambient
    · exact ⟨f.ker.toAffineSubspace,fun _ hx => sub _ hx,by rw [Submodule.toAffineSubspace_direction]⟩

end Green51HigherCircuitCovers

#print axioms Green51HigherCircuitCovers.kernel_above
#print axioms Green51HigherCircuitCovers.guaranteed_above
