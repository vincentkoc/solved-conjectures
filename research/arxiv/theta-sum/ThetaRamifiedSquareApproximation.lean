import ThetaRamifiedMomentBudget
import ThetaRamifiedHarmonicGrid

/-! Uniform approximation of the composite-conductor primitive odd mean by arbitrary positive harmonic supports containing an initial interval. -/
namespace Arxiv.«2501.03234».ThetaRamifiedSquareApproximation
open Finset Filter Real DirichletCharacter ThetaPrimitiveMomentScale ThetaPrimitiveMomentLower
open ThetaRamifiedHarmonicGrid ThetaConductorHarmonicTail ThetaHarmonicProductGrid
noncomputable section

theorem cost_budget : ∀ᶠ q : ℕ in atTop,cost q (cutoff q)≤ scale q^120 := by
  filter_upwards [parameters] with q h
  obtain ⟨hx,hD,hL,_,hN,hpos,hq,_⟩ := h
  let x := scale q
  have hx₁ : 1≤x := by dsimp [x];linarith
  have H : (harmonic (cutoff q):ℝ)≤x := (harmonic_le_one_add_log _).trans <|
    (add_le_add_right (log_le_log (Nat.cast_pos.mpr hpos) (by exact_mod_cast hq)) 1).trans hL
  have H₀ : 0≤(harmonic (cutoff q):ℝ) := by exact_mod_cast (harmonic_pos hpos.ne').le
  calc
    _ ≤ 2*x^2*(x^16)^2*x^4 := by dsimp [cost];gcongr
    _ ≤ x*x^2*(x^16)^2*x^4 := by gcongr;dsimp [x];linarith
    _ = x^39 := by ring
    _ ≤ _ := pow_le_pow_right₀ hx₁ (by decide)

theorem arbitrary {ε : ℝ} (he : 0<ε) :
    ∀ᶠ M : ℕ in atTop,∀ s : Finset ℕ,Ico 1 M⊆s → 0∉s →
    ∀ᶠ q : ℕ in atTop,∀ [NeZero q],Odd q →
      ∑ χ∈good q,‖LFunction χ 1^2-poly s χ^2‖^2 ≤ ε*(good q).card := by
  obtain ⟨D,hD⟩ := ThetaShortPrimeDiagonal.converges
  have δ : 0<ε/16 := by positivity
  have near := hD.eventually (Metric.ball_mem_nhds D δ)
  filter_upwards [near] with M hM
  intro s hs hz
  let N := 1+∑ j∈s,j
  filter_upwards [ThetaPrimeSquareMeanLimit.cutoff_top.eventually_ge_atTop N,
    ThetaPrimeSquareMeanLimit.cutoff_top.eventually near,ThetaRamifiedMomentBudget.error δ,
    ThetaRamifiedMomentBudget.relative δ,cost_budget] with q hN hD hE hR hc
  intro inst ho
  have hn : s⊆Ico 1 (cutoff q) := by
    intro j hj
    have H := single_le_sum (f:=fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hj
    have : j≠0 := fun e => hz (e ▸ hj)
    apply mem_Ico.mpr;dsimp [N] at hN;omega
  have hpos : 0<cutoff q := by dsimp [N] at hN;omega
  have H := gap (q:=q) hpos hs hn
  have jac : diagonal (cutoff q)-diagonal M ≤ ε/8 := by
    have a := (abs_lt.mp (show |diagonal M-D|<ε/16 from hM)).1
    have b := (abs_lt.mp (show |diagonal (cutoff q)-D|<ε/16 from hD)).2
    linarith only [a,b]
  let L := fun χ : DirichletCharacter ℂ q => LFunction χ 1^2
  let B := fun χ : DirichletCharacter ℂ q => shortSum (cutoff q) χ^2
  let A := fun χ : DirichletCharacter ℂ q => poly s χ^2
  have pt (χ : DirichletCharacter ℂ q) (_ : χ∈good q) :
      ‖L χ-A χ‖^2 ≤ 2*‖L χ-B χ‖^2+2*‖B χ-A χ‖^2 := by
    have e := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub (L χ) (B χ) (A χ)) 2
    nlinarith only [e,sq_nonneg (‖L χ-B χ‖-‖B χ-A χ‖)]
  have F := sum_le_sum pt
  simp only [sum_add_distrib,←mul_sum] at F
  have G := H.trans (add_le_add (mul_le_mul_of_nonneg_left jac (Nat.cast_nonneg _)) (hc.trans (hR ho)))
  have E := @hE inst ho
  change (∑ χ∈good q,‖L χ-B χ‖^2) ≤ _ at E
  change (∑ χ∈good q,‖B χ-A χ‖^2) ≤ _ at G
  change (∑ χ∈good q,‖L χ-A χ‖^2) ≤ _
  nlinarith only [F,G,E,mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) (good q).card)]

#print axioms cost_budget
#print axioms arbitrary
end
end Arxiv.«2501.03234».ThetaRamifiedSquareApproximation
