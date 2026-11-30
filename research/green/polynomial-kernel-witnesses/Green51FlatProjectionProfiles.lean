import Green51HilbertRankObstructions
import Green51SubquadraticSumsetComplement

/-! # Codimension bounds from the quadratic evaluation rank of a sumset complement -/

open scoped Pointwise

open Finset Filter Real Green53ParityThreshold Green51Hyperplane
open scoped Classical BigOperators Topology Pointwise
namespace Green51PolynomialWitnesses

theorem fixed_k (k : ℕ) (hk : 0 < k) {c : ℝ} (hc : 0 < c) (upper : 2 * π * c ^ 2 < 2) :
    ∃ K : ℕ,0 < K ∧ ∀ᶠ n : ℕ in atTop,∀ A : Finset (𝔽₂ n),1 / 2 - c / √(n : ℝ) ≤ (A.dens : ℝ) →
      (∃ f : (𝔽₂ n) →ₗ[F] (Fin k → F),∀ x ∈ f.ker,x ∈ A + A) ∨
        n ^ k ≤ evaluationRank k (A + A)ᶜ * K ^ k := by
  classical
  obtain ⟨h,_,hp,layers⟩ := Green51SparseDirections.density_band k hc upper
  refine ⟨2 * (h + 1) * h,by positivity,?_⟩
  filter_upwards [layers,eventually_ge_atTop ((2 * k) * (h + 1))] with n layer large
  obtain ⟨s,low,room⟩ := layer
  intro A dense
  by_cases fit : ∃ f : (𝔽₂ n) →ₗ[F] (Fin k → F),∀ x ∈ (A + A)ᶜ,f x ≠ 0
  · obtain ⟨f,hf⟩ := fit
    exact Or.inl ⟨f,fun x hx => by by_contra absent;exact hf x (mem_compl.mpr absent) (LinearMap.mem_ker.mp hx)⟩
  have girth := Green51GirthFrame.girth_of_density A s (low.trans_le dense)
  have many := rank_power (A + A)ᶜ (2 * s + 3) k h _ (by omega) hk (by
    simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] using girth) fit room
  exact Or.inr (Green51SparseDirections.amplify n k h _ large many)

theorem low_rank_kernel (k : ℕ) (hk : 0 < k) {c : ℝ} (hc : 0 < c) (upper : 2 * π * c ^ 2 < 2)
    (A : (n : ℕ) → Finset (𝔽₂ n)) (dense : ∀ᶠ n : ℕ in atTop,1 / 2 - c / √(n : ℝ) ≤ ((A n).dens : ℝ))
    (small : Tendsto (fun n : ℕ => (evaluationRank k (A n + A n)ᶜ : ℝ) / (n : ℝ) ^ k) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,∃ f : (𝔽₂ n) →ₗ[F] (Fin k → F),∀ x ∈ f.ker,x ∈ A n + A n := by
  obtain ⟨K,kp,bound⟩ := fixed_k k hk hc upper
  have pos : 0 < (K : ℝ) ^ k := by positivity
  filter_upwards [dense,bound,small.eventually_lt_const (one_div_pos.mpr pos),
      eventually_gt_atTop (0 : ℕ)] with n dn all few hn
  rcases all (A n) dn with yes | many
  · exact yes
  have np : 0 < (n : ℝ) ^ k := by positivity
  have upper' := (div_lt_div_iff₀ np pos).mp few
  have lower' : (n : ℝ) ^ k ≤ (evaluationRank k (A n + A n)ᶜ : ℝ) * (K : ℝ) ^ k := by exact_mod_cast many
  linarith

end Green51PolynomialWitnesses

#print axioms Green51PolynomialWitnesses.fixed_k
#print axioms Green51PolynomialWitnesses.low_rank_kernel
