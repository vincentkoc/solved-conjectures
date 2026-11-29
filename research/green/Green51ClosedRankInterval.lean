import Green51ClosedCircuitRank
import Green51LogDensityWindow

/-! # A closed rank inequality for the exact coset dimension -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise
namespace Green51CircuitBoundary
open Green51Hyperplane

theorem kernel_above (s n : ℕ) (hs : 0 < s) (rank : n ≤ 3 * s + 3)
    (A : Finset (𝔽₂ n)) (large : threshold (2 * s) < (A.dens : ℝ)) :
    ∃ f : (𝔽₂ n) →ₗ[F] F × F, ∀ x ∈ f.ker, x ∈ A + A := by
  classical
  let D := (A + A)ᶜ
  have short := Green51GirthFrame.girth_of_density A s large
  have rk : 2 * Module.finrank F (𝔽₂ n) ≤ 3 * ((2 * (s + 1) + 1) - 1) := by
    simpa [𝔽₂, 𝔽] using (show 2 * n ≤ 3 * ((2 * (s + 1) + 1) - 1) by omega)
  obtain ⟨f, nz⟩ := rank_four_closed D (2 * (s + 1) + 1) (by omega) rk short
  exact ⟨f, fun x hx => by
    by_contra absent
    exact nz x (by simpa [D] using absent) (LinearMap.mem_ker.mp hx)⟩

theorem exact_interval (s n : ℕ) (hs : 0 < s) (hn : 2 ≤ n) (rank : n ≤ 3 * s + 3)
    {α : ℝ} (lower : threshold (2 * s) < α) (upper : α ≤ threshold n) :
    Green51.guaranteedMaxCosetDim n α = n - 2 := by
  have one : α ≤ 1 := by
    apply upper.trans
    change 1 / 2 - halfLayer (n / 2) ≤ 1
    linarith [halfLayer_pos (n / 2)]
  have no := mt (guaranteed_hyperplane_iff hn one).mp (not_lt_of_ge upper)
  have low := guaranteed_lower_of_two_coordinates (n := n) one (fun A ha =>
    kernel_above s n hs rank A (lower.trans_le ha))
  omega

theorem boundary_interval {n : ℕ} (hn : 4 ≤ n) {α : ℝ}
    (lower : threshold (2 * ((n - 1) / 3)) < α) (upper : α ≤ threshold n) :
    Green51.guaranteedMaxCosetDim n α = n - 2 :=
  exact_interval ((n - 1) / 3) n (by omega) (by omega) (by omega) lower upper

end Green51CircuitBoundary
#print axioms Green51CircuitBoundary.kernel_above
#print axioms Green51CircuitBoundary.exact_interval
#print axioms Green51CircuitBoundary.boundary_interval
