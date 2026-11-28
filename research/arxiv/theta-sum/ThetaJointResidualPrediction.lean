import ThetaLocalPeriodicPrediction

/-! One and the same periodic model approximates both the ordinary prime
population and every sufficiently late admissible short interval. -/
namespace Arxiv.«2501.03234».ThetaJointResidualPrediction
open Real Filter Finset ThetaLocalPrimeCounts ThetaCharacterPrimeMeans ThetaPrimeLaw ThetaDiagonalConstant
open ThetaPrimeTailTransfer ThetaLocalDyadicReference ThetaLocalModelComparison ThetaPeriodMeans ThetaCalibratedCone
open ThetaLocalPeriodicPrediction
noncomputable section

theorem joint {e : ℕ} (he : 32≤e) (h48 : e≤48) (hk : Kernel e) {θ : ℝ}
    (hθ : (e:ℝ)/64<θ) (hθ₁ : θ≤1) (h : Ordinary θ) {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ) :
    ∃ T V : ℕ, (∀ᶠ X : ℕ in atTop,
      (∑ p∈Nat.primesLE X,(residual p-residualModel T V p)^2)≤δ*X.primeCounting) ∧
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, H≤X → (X:ℝ)^θ≤H →
      avg X H (fun p => (residual p-residualModel T V p)^2)≤ε := by
  obtain ⟨C,hC,hπ⟩ := pi_bound
  obtain ⟨T,V,hg⟩ := global_square (lt_min (show 0<ε/(2*C) by positivity) hδ)
  let b := residualModel T V
  let w (p : ℕ) := -b p
  have hw : OnMod T.factorial w := fun p => congrArg Neg.neg (residualModel_periodic T V p)
  obtain ⟨D,_,hD⟩ := periodic_bound (Nat.factorial_pos _) hw
  have hc := ThetaLocalMomentComparison.original he h48 hk hθ hθ₁ h (Nat.factorial_pos T)
    (fun _ => (1:ℝ)) w (fun _ => rfl) hw (fun _ => by norm_num) hD 2 (half_pos hε)
  refine ⟨T,V,?_,?_⟩
  · filter_upwards [hg] with X hX
    exact hX.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _))
  have hg' : ∀ᶠ X : ℕ in atTop, (∑ p∈Nat.primesLE X,(residual p-residualModel T V p)^2)≤ε/(2*C)*X.primeCounting :=
    hg.mono (fun X hX => hX.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)))
  filter_upwards [hπ,twice.eventually hg',hc,ThetaLocalMomentBudgets.count h,eventually_ge_atTop (1:ℕ)]
    with X hπ hglob hc hcnt hX
  have hmass := (hcnt X le_rfl (full_length hX hθ₁)).1
  let f (p : ℕ) := (residual p-b p)^2
  have hmean : avg X X f≤ε/2 := by
    rw [avg,div_le_iff₀ hmass]
    apply (sum_le_sum_of_subset_of_nonneg (fun _ hp => sample_sub hp (le_refl X)) (fun _ _ _ => sq_nonneg _)).trans
    apply hglob.trans
    apply (mul_le_mul_of_nonneg_left hπ (show 0≤ε/(2*C) by positivity)).trans_eq
    field_simp
  intro H hHX hlen
  have hh := hc H hHX hlen
  have eqf : (fun p : ℕ => (1:ℝ)*(w p+residual p)^2)=f := by funext p;dsimp [w,f];ring
  change |avg X H (fun p => 1*(w p+residual p)^2)-avg X X (fun p => 1*(w p+residual p)^2)|≤ε/2 at hh
  rw [eqf] at hh
  change avg X H f≤ε
  linarith only [(le_abs_self _).trans hh,hmean]

#print axioms joint
end
end Arxiv.«2501.03234».ThetaJointResidualPrediction
