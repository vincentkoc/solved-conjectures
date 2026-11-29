import Green51ProjectedCircuit
import Green51LogDensityWindow

/-! # The exact codimension-two interval from circuit coordinates -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise
namespace Green51CircuitMatching
open Green51Hyperplane

theorem kernel_above (s n : ℕ) (rank : n ≤ 3 * s + 2)
    (A : Finset (𝔽₂ n)) (large : threshold (2 * s) < (A.dens : ℝ)) :
    ∃ f : (𝔽₂ n) →ₗ[F] F × F, ∀ x ∈ f.ker, x ∈ A + A := by
  classical
  let D := (A + A)ᶜ
  have short := Green51GirthFrame.girth_of_density A s large
  have rk : 2 * Module.finrank F (𝔽₂ n) < 3 * ((2 * (s + 1) + 1) - 1) := by
    simpa [𝔽₂, 𝔽] using (show 2 * n < 3 * ((2 * (s + 1) + 1) - 1) by omega)
  obtain ⟨f, nz⟩ := rank_four_colouring D (2 * (s + 1) + 1) rk short
  exact ⟨f, fun x hx => by
    by_contra absent
    exact nz x (by simpa [D] using absent) (LinearMap.mem_ker.mp hx)⟩

theorem exact_interval (s n : ℕ) (hn : 2 ≤ n) (rank : n ≤ 3 * s + 2)
    {α : ℝ} (lower : threshold (2 * s) < α) (upper : α ≤ threshold n) :
    Green51.guaranteedMaxCosetDim n α = n - 2 := by
  have one : α ≤ 1 := by
    apply upper.trans
    change 1 / 2 - halfLayer (n / 2) ≤ 1
    linarith [halfLayer_pos (n / 2)]
  have no := mt (guaranteed_hyperplane_iff hn one).mp (not_lt_of_ge upper)
  have low := guaranteed_lower_of_two_coordinates (n := n) one (fun A ha =>
    kernel_above s n rank A (lower.trans_le ha))
  omega

theorem thirds_interval {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (lower : threshold (2 * (n / 3)) < α) (upper : α ≤ threshold n) :
    Green51.guaranteedMaxCosetDim n α = n - 2 :=
  exact_interval (n / 3) n hn (by omega) lower upper

theorem dimension_1024 {α : ℝ} (lower : threshold 682 < α) (upper : α ≤ threshold 1024) :
    Green51.guaranteedMaxCosetDim 1024 α = 1022 :=
  thirds_interval (by decide) lower upper

end Green51CircuitMatching
#print axioms Green51CircuitMatching.kernel_above
#print axioms Green51CircuitMatching.exact_interval
#print axioms Green51CircuitMatching.thirds_interval
#print axioms Green51CircuitMatching.dimension_1024
