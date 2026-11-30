import Green51MeanSquareOfExtensions

/-! # A variance bound for a function of a uniformly sampled subset -/

open scoped Pointwise

open Finset
namespace Green51UniformSliceConcentration
open scoped Classical BigOperators
variable {ι : Type*} [DecidableEq ι]

theorem subset_second_moment (E : Finset ι) (k : ℕ) (w : Finset ι→ℝ) {L : ℝ} (pos : 0≤L)
    (room : k≤E.card) (dif : swap_bound E k w L) :
    (∑ A∈E.powersetCard k,(w A)^2)/(E.powersetCard k).card≤
      ((∑ A∈E.powersetCard k,w A)/(E.powersetCard k).card)^2+k*L^2 := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    have past : k<E.card := room
    have prev := ih (completion E w) past.le (completion_swap E w pos dif)
    rw [mean_step E past (fun A => (w A)^2),mean_step E past w]
    let S := E.powersetCard k
    have poss : (0:ℝ)<S.card := by
      dsimp [S];rw [card_powersetCard];exact_mod_cast Nat.choose_pos past.le
    have bounds := sum_le_sum (step_square E past w pos dif)
    have upper : (∑ A∈S,completion E (fun B => (w B)^2) A)/S.card≤
        (∑ A∈S,(completion E w A)^2)/S.card+L^2 := by
      apply (div_le_iff₀ poss).mpr
      rw [add_mul,div_mul_cancel₀ _ (ne_of_gt poss)]
      simpa [S,sum_add_distrib,mul_comm] using bounds
    dsimp only [S] at upper
    push_cast
    linarith only [upper,prev]

theorem subset_variance_bound (E : Finset ι) (k : ℕ) (w : Finset ι→ℝ) {L : ℝ} (pos : 0≤L)
    (room : k≤E.card) (dif : swap_bound E k w L) :
    let S := E.powersetCard k
    let μ := (∑ A∈S,w A)/S.card
    (∑ A∈S,(w A-μ)^2)/S.card≤k*L^2 := by
  dsimp only
  let S := E.powersetCard k
  let m := (∑ A∈S,w A)/S.card
  let f (A : Finset ι) := w A-m
  have diff : swap_bound E k f L := by
    intro T sub sz x hx y hy
    simpa [f] using dif T sub sz x hx y hy
  have center : (∑ A∈S,f A)/S.card=0 := by
    have sPos : (0:ℝ)<S.card := by
      dsimp [S];rw [card_powersetCard];exact_mod_cast Nat.choose_pos room
    simp [f,m,sum_sub_distrib,mul_div_cancel₀ _ (ne_of_gt sPos),ne_of_gt sPos]
  have h := subset_second_moment E k f pos room diff
  change _≤((∑ A∈S,f A)/S.card)^2+k*L^2 at h
  simpa only [center,zero_pow (by decide : 2≠0),zero_add] using h

end Green51UniformSliceConcentration

#print axioms Green51UniformSliceConcentration.subset_second_moment
#print axioms Green51UniformSliceConcentration.subset_variance_bound
