import Green51MaskVacancyMoment

/-! # Exponential upper tail for nearly complete sumsets -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51UniformSliceSpectrum Green51UniformSliceConcentration
open Green51BalancedOmissions Green51PartitionFailure
open scoped Classical Pointwise BigOperators

namespace Green51MaskApproximation

theorem mean_vacancy {n s : ℕ} {K : ℝ} (room : 4*s ≤ Fintype.card (Cube n))
    (bound : (s : ℝ)^2 ≤ K*(Fintype.card (Cube n) : ℝ)) :
    let M := Fintype.card (Cube n)-1
    (M : ℝ)*exp (-K) ≤ (M : ℝ)-layer_mean n s 1 := by
  classical
  let M := Fintype.card (Cube n)-1
  let S := Green51UniformSliceSpectrum.slice n s
  let U := (univ : Finset (Cube n)).erase 0
  have cnt : U.card=M := by simp [U,M]
  have den : 0 < (S.card : ℝ) := by
    dsimp [S];rw [slice_card]
    exact_mod_cast Nat.choose_pos (show s ≤ Fintype.card (Cube n) by omega)
  have point (x : Cube n) (hx : x ∈ U) :
      exp (-K)*(S.card : ℝ) ≤ ((avoiding univ {x} s).card : ℝ) := by
    apply (le_div_iff₀ den).mp
    simpa only [S,slice_card,omission_rate,card_univ] using
      singleton_rate (mem_erase.mp hx).1 room bound
  have sum := sum_le_sum point
  have swap : (∑ x ∈ U,((avoiding univ {x} s).card : ℝ))=∑ A ∈ S,((vacant A).card : ℝ) := by
    exact_mod_cast (vacancy_incidence n s).symm
  rw [swap,sum_const,nsmul_eq_mul,cnt] at sum
  have total : (∑ A ∈ S,((vacant A).card : ℝ)) + (∑ A ∈ S,(punctured_layer A 1 : ℝ)) =
      (S.card : ℝ)*M := by
    rw [←sum_add_distrib]
    calc _ = ∑ _A ∈ S,(M : ℝ) := sum_congr rfl (fun A _ => by exact_mod_cast vacancy_split A)
         _ = _ := by simp
  change (M : ℝ)*exp (-K) ≤ (M : ℝ)-(∑ A ∈ S,(punctured_layer A 1 : ℝ))/S.card
  rw [le_sub_comm,div_le_iff₀ den]
  nlinarith only [sum,total]

noncomputable def almost_full (n s u : ℕ) :=
  (Green51UniformSliceSpectrum.slice n s).filter fun A => ((A+A)ᶜ).card ≤ u

theorem vacancy_le {n : ℕ} (A : Finset (Cube n)) :
    (vacant A).card ≤ ((A+A)ᶜ).card :=
  card_le_card (fun _ hx => mem_compl.mpr (mem_filter.mp hx).2)

theorem almost_full_tail {n s u : ℕ} {K t τ : ℝ} (room : 4*s ≤ Fintype.card (Cube n))
    (size : (s : ℝ)^2 ≤ K*(Fintype.card (Cube n) : ℝ)) (non : 0 ≤ t) (step : t*s ≤ 1)
    (threshold : τ+(u : ℝ) ≤ ((Fintype.card (Cube n)-1 : ℕ) : ℝ)*exp (-K)) :
    ((almost_full n s u).card : ℝ)/(Green51UniformSliceSpectrum.slice n s).card ≤ 2*exp (s*(t*s)^2-t*τ) := by
  classical
  have sub : almost_full n s u ⊆ single_failures n s 1 τ := by
    intro A ha
    obtain ⟨ins,cost⟩ := mem_filter.mp ha
    have missing := (vacancy_le A).trans cost
    have ar : ((vacant A).card : ℝ) ≤ u := by exact_mod_cast missing
    have cover : ((vacant A).card : ℝ)+(punctured_layer A 1 : ℝ)=
        ((Fintype.card (Cube n)-1 : ℕ) : ℝ) := by exact_mod_cast vacancy_split A
    have mean := mean_vacancy room size
    dsimp only at mean
    exact mem_filter.mpr ⟨ins,(show τ ≤ (punctured_layer A 1 : ℝ)-layer_mean n s 1 by
      linarith only [threshold,ar,cover,mean]).trans (le_abs_self _)⟩
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (by positivity)).trans
  exact exponential_single (by omega) 1 non step

end Green51MaskApproximation

#print axioms Green51MaskApproximation.mean_vacancy
#print axioms Green51MaskApproximation.vacancy_le
#print axioms Green51MaskApproximation.almost_full_tail
