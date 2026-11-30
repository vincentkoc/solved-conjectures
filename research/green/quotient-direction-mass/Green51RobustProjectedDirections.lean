import Green51QuotientEvaluationRank
import Green51FlatProjectionProfiles

/-! # Many occupied quotient cosets for any low-rank projection loss -/

open scoped Pointwise

open Finset Module Filter Real Green53ParityThreshold Green51Hyperplane Green51PolynomialWitnesses
open scoped BigOperators Classical Pointwise Topology
namespace Green51QuotientDirections

theorem uniform_projection (k : ℕ) {c : ℝ} (hc : 0 < c) (upper : 2 * π * c ^ 2 < 2) :
    ∃ L : ℕ,0 < L ∧ ∀ᶠ n : ℕ in atTop,∀ A : Finset (𝔽₂ n),1 / 2 - c / √(n : ℝ) ≤ (A.dens : ℝ) →
      (∃ f : (𝔽₂ n) →ₗ[F] (Fin (k + 1) → F),∀ x ∈ f.ker,x ∈ A + A) ∨
      ∀ W : Submodule F (𝔽₂ n),L * finrank F W ≤ n →
        n ^ (k + 1) ≤ L * ((A + A)ᶜ.image W.mkQ).card := by
  obtain ⟨K,kp,bound⟩ := Green51PolynomialWitnesses.fixed_k (k + 1) (by omega) hc upper
  let M := K ^ (k + 1)
  let L := 2 * (k + 1) * M
  have mp : 0 < M := pow_pos kp _
  refine ⟨L,by dsimp [L];positivity,?_⟩
  filter_upwards [bound,eventually_gt_atTop (0 : ℕ)] with n bn hn
  intro A dense
  rcases bn A dense with yes | large
  · exact Or.inl yes
  right
  intro W small
  let D := (A + A)ᶜ
  let q := (D.image W.mkQ).card
  let t := finrank F W
  have rank : evaluationRank (k + 1) D ≤ q + t * ((k + 1) * n ^ k) :=
    (quotient_rank k D W).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (monomial_count n k hn)) _)
  change n ^ (k + 1) ≤ evaluationRank (k + 1) D * M at large
  change L * t ≤ n at small
  change n ^ (k + 1) ≤ L * q
  have mass := large.trans (Nat.mul_le_mul_right M rank)
  have room := Nat.mul_le_mul_right (n ^ k) small
  have coeff : 2 * M ≤ L := by dsimp [L];nlinarith only [k.zero_le,M.zero_le]
  have order := Nat.mul_le_mul_right q coeff
  dsimp only [L] at room
  rw [pow_succ] at mass ⊢
  nlinarith only [mass,room,order]

theorem projected_sparse (k : ℕ) {c : ℝ} (hc : 0 < c) (upper : 2 * π * c ^ 2 < 2)
    (A : (n : ℕ) → Finset (𝔽₂ n)) (W : (n : ℕ) → Submodule F (𝔽₂ n))
    (dense : ∀ᶠ n : ℕ in atTop,1 / 2 - c / √(n : ℝ) ≤ ((A n).dens : ℝ))
    (small : Tendsto (fun n : ℕ => (finrank F (W n) : ℝ) / n) atTop (𝓝 0))
    (sparse : Tendsto (fun n : ℕ => ((((A n + A n)ᶜ.image (W n).mkQ).card : ℕ) : ℝ) /
        (n : ℝ) ^ (k + 1)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,∃ f : (𝔽₂ n) →ₗ[F] (Fin (k + 1) → F),∀ x ∈ f.ker,x ∈ A n + A n := by
  obtain ⟨L,lp,bound⟩ := uniform_projection k hc upper
  have pos : 0 < (L : ℝ) := by exact_mod_cast lp
  filter_upwards [dense,bound,small.eventually_lt_const (one_div_pos.mpr pos),
      sparse.eventually_lt_const (one_div_pos.mpr pos),eventually_gt_atTop (0 : ℕ)] with n dn all narrow few hn
  rcases all (A n) dn with yes | many
  · exact yes
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have wr := (div_lt_div_iff₀ np pos).mp narrow
  have room : L * finrank F (W n) ≤ n := by
    exact_mod_cast (show (L : ℝ) * finrank F (W n) ≤ n by linarith)
  have size := many (W n) room
  have hi := (div_lt_div_iff₀ (pow_pos np (k + 1)) pos).mp few
  have lo : (n : ℝ) ^ (k + 1) ≤ L * (((A n + A n)ᶜ.image (W n).mkQ).card : ℝ) := by exact_mod_cast size
  linarith

end Green51QuotientDirections

#print axioms Green51QuotientDirections.uniform_projection
#print axioms Green51QuotientDirections.projected_sparse
