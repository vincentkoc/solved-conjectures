import Green26SharpEnergySpectrum
import Green26OrderedCubeCollisions

/-! # A sumset consequence of the ternary collision gap -/

open Finset Green26TernaryDifferenceWeights Green26RowKernelGeometry Green26TernarySupportMatching
  Green26MixedCubeEnergy Green26MatchedRowEvaluation Green26OrderedCubeCollisions
open scoped Pointwise

namespace Green26TwoCubeSumsetCard

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem card_cube (φ : Frame ι) : #(cube φ) = 2^Fintype.card ι := by
  classical
  have h := corner_card φ 0
  simpa [corners,weight,digit] using h

theorem ternary_pair (c z : F) (hc : c ≠ 0) :
    ∃ a b : F, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ c*a+b=z := by
  have h : ∀ c z : F, c = 0 ∨
      ∃ a b : F, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ c*a+b=z := by decide
  exact (h c z).resolve_left hc

theorem monomial_sum (φ ψ : Frame ι) (h : Monomial (φ.trans ψ.symm)) :
    cube φ + cube ψ = univ := by
  classical
  obtain ⟨σ,hσ,hoff⟩ := h
  apply eq_univ_of_forall
  intro z
  choose a b ha hb he using fun r =>
    ternary_pair (entry (φ.trans ψ.symm) r (σ r)) (ψ.symm z r) (hσ r)
  refine mem_add.mpr ⟨φ (permute σ a),?_,ψ b,?_,?_⟩
  · rw [mem_cube,φ.symm_apply_apply]
    simp only [standard,mem_filter,mem_univ,true_and]
    exact fun r => ha (σ.symm r)
  · rw [mem_cube,ψ.symm_apply_apply]
    simpa only [standard,mem_filter,mem_univ,true_and] using hb
  · apply ψ.symm.injective
    rw [map_add,ψ.symm_apply_apply]
    ext r
    change (φ.trans ψ.symm) (permute σ a) r + b r = ψ.symm z r
    rw [row_single _ σ a r (hoff r)]
    exact he r

theorem energy_support (φ ψ : Frame ι) :
    16^Fintype.card ι ≤ #(cube φ + cube ψ) * energy (φ.trans ψ.symm) := by
  have h := le_card_add_mul_addEnergy (cube φ) (cube ψ)
  rw [card_cube,card_cube,physical_energy] at h
  convert! h using 1
  rw [← pow_add,show (16:ℕ) = 2^4 by decide,← pow_mul,← pow_mul,Nat.mul_comm]


theorem nonmonomial_support (φ ψ : Frame ι) (hn : ¬ Monomial (φ.trans ψ.symm)) :
    18 * 16^Fintype.card ι ≤ #(cube φ + cube ψ) * (17 * 6^Fintype.card ι) := by
  calc
    _ ≤ 18 * (#(cube φ + cube ψ) * energy (φ.trans ψ.symm)) := by
      exact Nat.mul_le_mul_left _ (energy_support φ ψ)
    _ = #(cube φ + cube ψ) * (18 * energy (φ.trans ψ.symm)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (second_bound _ hn)

theorem positive_dim_support (φ ψ : Frame ι) (hn : 0 < Fintype.card ι) :
    18 * 16^Fintype.card ι ≤ #(cube φ + cube ψ) * (17 * 6^Fintype.card ι) := by
  by_cases h : Monomial (φ.trans ψ.symm)
  · rw [monomial_sum φ ψ h,card_univ,Fintype.card_fun,ZMod.card]
    calc
      _ ≤ 17 * 18^Fintype.card ι := by
        obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        rw [he,pow_succ,pow_succ]
        have h' : (16:ℕ)^n ≤ 18^n := Nat.pow_le_pow_left (by decide) _
        omega
      _ = _ := by rw [show (18:ℕ) = 3*6 by decide,mul_pow]; ring
  · exact nonmonomial_support φ ψ h

end Green26TwoCubeSumsetCard

#print axioms Green26TwoCubeSumsetCard.card_cube
#print axioms Green26TwoCubeSumsetCard.ternary_pair
#print axioms Green26TwoCubeSumsetCard.monomial_sum
#print axioms Green26TwoCubeSumsetCard.energy_support
#print axioms Green26TwoCubeSumsetCard.nonmonomial_support
#print axioms Green26TwoCubeSumsetCard.positive_dim_support
