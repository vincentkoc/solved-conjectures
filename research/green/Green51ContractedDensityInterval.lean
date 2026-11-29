import Green51ContractedCircuitColouring
import Green51LogDensityWindow

/-! # Exact dimension and a linear kernel from the pair-counting bound -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise
namespace Green51CircuitContraction
open Green51Hyperplane

/-- A double above the finite density threshold contains the common kernel of two linear coordinates. -/
theorem kernel_above (s n e : ℕ) (rank : n ≤ 2 * (s + 1) + e)
    (room : 2^e * (4 * (e + 1)) * (e + 1).choose 2 < (2 * (s + 1)).choose 2)
    (A : Finset (𝔽₂ n)) (large : threshold (2 * s) < (A.dens : ℝ)) :
    ∃ f : (𝔽₂ n) →ₗ[F] F × F, ∀ x ∈ f.ker, x ∈ A + A := by
  classical
  let D := (A + A)ᶜ
  have short := Green51GirthFrame.girth_of_density A s large
  have rk : Module.finrank F (𝔽₂ n) ≤ (2 * (s + 1) + 1) - 1 + e := by simpa [𝔽₂, 𝔽] using rank
  obtain ⟨f, nz⟩ := linear_four_colouring D (2 * (s + 1) + 1) e rk (by simpa using room) short
  exact ⟨f, fun x hx => by
    by_contra absent
    exact nz x (by simpa [D] using absent) (LinearMap.mem_ker.mp hx)⟩

/-- The Hamming-ball upper bound and the common kernel determine the literal guarantee on this interval. -/
theorem exact_interval (s n e : ℕ) (hn : 2 ≤ n) (rank : n ≤ 2 * (s + 1) + e)
    (room : 2^e * (4 * (e + 1)) * (e + 1).choose 2 < (2 * (s + 1)).choose 2)
    {α : ℝ} (lower : threshold (2 * s) < α) (upper : α ≤ threshold n) :
    Green51.guaranteedMaxCosetDim n α = n - 2 := by
  have one : α ≤ 1 := by
    apply upper.trans
    change 1 / 2 - halfLayer (n / 2) ≤ 1
    linarith [halfLayer_pos (n / 2)]
  have no := mt (guaranteed_hyperplane_iff hn one).mp (not_lt_of_ge upper)
  have low := guaranteed_lower_of_two_coordinates (n := n) one (fun A ha =>
    kernel_above s n e rank room A (lower.trans_le ha))
  omega

/-- In rank 1,024 the finite lower endpoint is the middle layer for rank 1,014. -/
theorem dimension_1024 {α : ℝ} (lower : threshold 1014 < α) (upper : α ≤ threshold 1024) :
    Green51.guaranteedMaxCosetDim 1024 α = 1022 :=
  exact_interval 507 1024 8 (by decide) (by decide) (by simp only [Nat.choose_two_right]; decide) lower upper

end Green51CircuitContraction
#print axioms Green51CircuitContraction.kernel_above
#print axioms Green51CircuitContraction.exact_interval
#print axioms Green51CircuitContraction.dimension_1024
