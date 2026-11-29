import ThetaPrimeSquareMeanLimit

/-! Arbitrary finite positive harmonic supports approximate the squared L-value once they contain an initial interval. -/
namespace Arxiv.«2501.03234».ThetaSparseSquareApproximation
open Finset Filter DirichletCharacter ThetaHarmonicProductGrid ThetaShortPrimeDiagonal
open ThetaPrimitiveMomentLower ThetaConductorHarmonicTail ThetaShortPrimitiveFourth
noncomputable section

variable {p : ℕ} [Fact p.Prime]
def poly (s : Finset ℕ) (χ : DirichletCharacter ℂ p) := ∑ n∈s,χ (n:ZMod p)/(n:ℂ)

theorem square (χ : DirichletCharacter ℂ p) (s : Finset ℕ) :
    poly s χ^2=∑ u∈s×ˢs,(w u:ℂ)*χ (label u:ZMod p) := by
  rw [poly,pow_two]
  simp [sum_product,w,label,ThetaHarmonicCollisions.coeff,Nat.cast_mul,map_mul,div_eq_mul_inv,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring

theorem mono_diag {s t : Finset (ℕ×ℕ)} (h : s⊆t) : ThetaShortPrimeDiagonal.diag s ≤ ThetaShortPrimeDiagonal.diag t :=
  (le_add_of_nonneg_left (sum_nonneg (fun i _ => sum_nonneg (fun j _ => term_nonneg i j)) :
    0≤ThetaShortPrimeDiagonal.diag (t\s))).trans (remainder h)

theorem gap {M N : ℕ} (hM : 0<M) {s : Finset ℕ} (hm : Ico 1 M ⊆ s) (hn : s⊆Ico 1 N)
    (hp : 2*N^2<p) :
    2*(∑ χ∈good p,‖poly s χ^2-shortSum M χ^2‖^2) ≤
      (p.totient:ℝ)*(diagonal N-diagonal M) := by
  have hl : grid M⊆s×ˢs := product_subset_product hm hm
  have hu : s×ˢs⊆grid N := product_subset_product hn hn
  have e (χ : DirichletCharacter ℂ p) : poly s χ^2-shortSum M χ^2 =
      ∑ i∈(s×ˢs)\grid M,(w i:ℂ)*χ (label i:ZMod p) := by
    rw [square,product_expansion χ hM]
    exact (eq_sub_of_add_eq (sum_sdiff (f:=fun i => (w i:ℂ)*χ (label i:ZMod p)) hl)).symm
  simp_rw [e]
  rw [exact_grid hp _ (sdiff_subset.trans hu)]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr ((remainder hl).trans (mono_diag hu))) (Nat.cast_nonneg _)

theorem approximates {ε : ℝ} (he : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ s : Finset ℕ, Ico 1 M⊆s → 0∉s →
    ∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],
      2*(∑ χ∈good p,‖LFunction χ 1^2-poly s χ^2‖^2) ≤ ε*p.totient := by
  obtain ⟨D,hD⟩ := converges
  have δ : 0<ε/8 := by positivity
  have hb := hD.eventually (Metric.ball_mem_nhds D δ)
  obtain ⟨B,hB⟩ := eventually_atTop.mp hb
  filter_upwards [eventually_ge_atTop (max 1 B),ThetaPrimeSquareMeanLimit.fixed δ] with M hM hL
  intro s hs hzero
  let N := M+1+∑ n∈s,n
  have hMN : M≤N := by dsimp [N];omega
  have hN : s⊆Ico 1 N := by
    intro n hn
    have h := single_le_sum (f:=fun j : ℕ => j) (fun j _ => Nat.zero_le _) hn
    have : n≠0 := fun e => hzero (e ▸ hn)
    exact mem_Ico.mpr ⟨by omega,by dsimp [N];omega⟩
  have hBM := (le_max_right 1 B).trans hM
  have hm := (abs_lt.mp (show |diagonal M-D|<ε/8 from hB M hBM)).1
  have hn := (abs_lt.mp (show |diagonal N-D|<ε/8 from hB N (hBM.trans hMN))).2
  filter_upwards [eventually_gt_atTop (2*N^2),hL] with p hp hL
  intro inst
  have G := (gap (p:=p) ((le_max_left 1 B).trans hM) hs hN hp).trans
    (mul_le_mul_of_nonneg_left (show diagonal N-diagonal M ≤ ε/4 by linarith) (Nat.cast_nonneg _))
  let L := fun χ : DirichletCharacter ℂ p => LFunction χ 1^2
  let A := fun χ : DirichletCharacter ℂ p => shortSum M χ^2
  let E := fun χ : DirichletCharacter ℂ p => poly s χ^2
  have pt (χ : DirichletCharacter ℂ p) (_ : χ∈good p) :
      ‖L χ-E χ‖^2 ≤ 2*‖L χ-A χ‖^2+2*‖E χ-A χ‖^2 := by
    have a := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub (L χ) (A χ) (E χ)) 2
    rw [norm_sub_rev (A χ) (E χ)] at a
    nlinarith only [a,sq_nonneg (‖L χ-A χ‖-‖E χ-A χ‖)]
  have H := sum_le_sum pt
  simp only [sum_add_distrib,←mul_sum] at H
  have J := @hL inst
  change 2*(∑ χ∈good p,‖L χ-A χ‖^2) ≤ _ at J
  change 2*(∑ χ∈good p,‖E χ-A χ‖^2) ≤ _ at G
  change 2*(∑ χ∈good p,‖L χ-E χ‖^2) ≤ _
  nlinarith only [H,J,G,mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) p.totient)]

#print axioms gap
#print axioms approximates
end
end Arxiv.«2501.03234».ThetaSparseSquareApproximation
