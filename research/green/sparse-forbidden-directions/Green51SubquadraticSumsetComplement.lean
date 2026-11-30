import Green51SparseDensityScale
import Green51SparseComplementKernels

/-! # Two-coordinate kernels throughout the sparse critical window -/

open scoped Pointwise

open Finset Filter Real Green53ParityThreshold Green51Hyperplane
open scoped Classical Topology Pointwise
namespace Green51SparseDirections

theorem fixed_k (k : ℕ) (hk : 0 < k) {c : ℝ} (hc : 0 < c) (upper : 2 * π * c ^ 2 < 2) :
    ∃ K : ℕ,0 < K ∧ ∀ᶠ n : ℕ in atTop,∀ A : Finset (𝔽₂ n),
      1 / 2 - c / √(n : ℝ) ≤ (A.dens : ℝ) →
        (∃ f : (𝔽₂ n) →ₗ[F] (Fin k → F),∀ x ∈ f.ker,x ∈ A + A) ∨
        n ^ k ≤ (A + A)ᶜ.card * K ^ k := by
  obtain ⟨h,_,hp,layers⟩ := density_band k hc upper
  refine ⟨2 * (h + 1) * h,by positivity,?_⟩
  filter_upwards [layers,eventually_ge_atTop ((2 * k) * (h + 1))] with n row big
  obtain ⟨s,low,rank⟩ := row
  intro A dense
  rcases kernel_or_size n s k h _ hk A (low.trans_le dense) rank with yes | many
  · exact Or.inl yes
  · exact Or.inr (amplify n k h _ big many)

theorem sparse_kernel (k : ℕ) (hk : 0 < k) {c : ℝ} (hc : 0 < c) (upper : 2 * π * c ^ 2 < 2)
    (A : (n : ℕ) → Finset (𝔽₂ n)) (dense : ∀ᶠ n : ℕ in atTop,1 / 2 - c / √(n : ℝ) ≤ ((A n).dens : ℝ))
    (sparse : Tendsto (fun n : ℕ => (((A n + A n)ᶜ.card : ℕ) : ℝ) / (n : ℝ) ^ k) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,∃ f : (𝔽₂ n) →ₗ[F] (Fin k → F),∀ x ∈ f.ker,x ∈ A n + A n := by
  obtain ⟨K,kp,uniform⟩ := fixed_k k hk hc upper
  have pos : 0 < (K : ℝ) ^ k := by positivity
  filter_upwards [dense,uniform,sparse.eventually_lt_const (one_div_pos.mpr pos),
      eventually_gt_atTop (0 : ℕ)] with n dn all small hn
  rcases all (A n) dn with yes | many
  · exact yes
  have np : 0 < (n : ℝ) ^ k := by positivity
  have upper' := (div_lt_div_iff₀ np pos).mp small
  have lower' : (n : ℝ) ^ k ≤ (((A n + A n)ᶜ.card : ℕ) : ℝ) * (K : ℝ) ^ k := by exact_mod_cast many
  linarith

theorem subquadratic {c : ℝ} (hc : 0 < c) (upper : 2 * π * c ^ 2 < 2)
    (A : (n : ℕ) → Finset (𝔽₂ n)) (dense : ∀ᶠ n : ℕ in atTop,1 / 2 - c / √(n : ℝ) ≤ ((A n).dens : ℝ))
    (sparse : Tendsto (fun n : ℕ => (((A n + A n)ᶜ.card : ℕ) : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,∃ f : (𝔽₂ n) →ₗ[F] (Fin 2 → F),∀ x ∈ f.ker,x ∈ A n + A n :=
  sparse_kernel 2 (by decide) hc upper A dense sparse

end Green51SparseDirections

#print axioms Green51SparseDirections.fixed_k
#print axioms Green51SparseDirections.sparse_kernel
#print axioms Green51SparseDirections.subquadratic
