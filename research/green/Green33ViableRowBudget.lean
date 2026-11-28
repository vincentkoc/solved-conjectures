import Green33ViableQuotientRows
import Green33KernelSlideMean

/-! Finite error in measuring robustness by full mixed cells. -/
open Finset Green33LayerSlides Green33SlideFloor Green33KernelLaw Green33SlideConcentration
open scoped Pointwise BigOperators
namespace Green33RobustKernel
variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ+}

private theorem event_mean {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] :
    (𝔼 a, if p a then (1 : ℝ) else 0) = ((univ.filter p).card : ℝ)/Fintype.card A := by
  rw [expect_eq_sum_div_card,card_filter,card_univ]
  simp

noncomputable def targetMiss (π : H →+ ZMod m) (T : Finset H) (y : H) : ℝ :=
  𝔼 h, if y ∉ displaced π T h + displaced π T h then (1 : ℝ) else 0

theorem miss_mean (π : H →+ ZMod m) (T : Finset H) :
    (𝔼 y : H, targetMiss π T y) = 1-meanCoverage π T := by
  rw [← mean_expect]
  unfold targetMiss
  rw [expect_comm,← Fintype.expect_const (ι := ZMod m → π.ker) (1 : ℝ),← expect_sub_distrib]
  apply expect_congr rfl
  intro h _
  simp only [Fintype.expect_const]
  let S := displaced π T h + displaced π T h
  change (𝔼 y : H, if y ∉ S then (1 : ℝ) else 0) = 1-(S.card : ℝ)/Fintype.card H
  rw [event_mean]
  have eq : (univ.filter fun y => y ∉ S) = Sᶜ := by ext; simp
  rw [eq,card_compl,Nat.cast_sub (card_le_univ _)]
  field_simp
#print axioms miss_mean

private theorem miss_nonneg (π : H →+ ZMod m) (T : Finset H) (y : H) : 0 ≤ targetMiss π T y := by
  unfold targetMiss
  rw [event_mean]
  positivity

/-- A nonviable row either has a diagonal, has more than R occupied
mixed pairs, or forfeits a definite proportion of its shifts. -/
theorem point_row_budget (π : H →+ ZMod m) (T : Finset H) (R : ℕ) (y : H) :
    (if π y ∉ viableRows π T then (1 : ℝ) else 0) ≤
      (if π y ∈ diagonalRows π T then 1 else 0) +
      (singlesRow π T (π y)).card/((R : ℝ)+1) +
      (Fintype.card π.ker : ℝ)^R * targetMiss π T y := by
  classical
  let K : ℝ := Fintype.card π.ker
  have kp : 0 < K := by dsimp [K]; positivity
  have term : 0 ≤ (Fintype.card π.ker : ℝ)^R * targetMiss π T y :=
    mul_nonneg (by positivity) (miss_nonneg ..)
  have denom : 0 < (R : ℝ)+1 := by positivity
  have qn : 0 ≤ ((singlesRow π T (π y)).card : ℝ)/((R : ℝ)+1) := by positivity
  by_cases v : π y ∈ viableRows π T
  · simp only [v,not_true_eq_false,if_false]
    split <;> linarith
  rw [if_pos v]
  by_cases diag : π y ∈ diagonalRows π T
  · rw [if_pos diag]; linarith
  rw [if_neg diag,zero_add]
  by_cases few : (singlesRow π T (π y)).card ≤ R
  · have no (i : ZMod m) (lo : i ∈ lowerLabels (π y)) :
        (layer π T i + layer π T (π y-i)).card < Fintype.card π.ker := by
      have ne : (layer π T i + layer π T (π y-i)).card ≠ Fintype.card π.ker :=
        fun eq => v (mem_filter.mpr ⟨mem_univ _,i,lo,eq⟩)
      have sz := rowSupport_card π T y i (π y-i) (by abel)
      exact lt_of_le_of_ne (sz ▸ card_le_univ _) ne
    have bound := miss_if_no_full_cell π T y R no few
    have eq : (univ.filter fun h : ZMod m → π.ker => y ∉ displaced π T h + displaced π T h) =
        (univ.filter fun h => y ∉ crossSet π (displaced π T h)) := by
      ext h; simp only [mem_filter,mem_univ,true_and,cross_off_diagonal π T h y diag]
    have same : targetMiss π T y =
        ((univ.filter fun h : ZMod m → π.ker => y ∉ crossSet π (displaced π T h)).card : ℝ)/K^m.val := by
      unfold targetMiss
      rw [event_mean,eq]
      simp [K,ZMod.card]
    rw [← same] at bound
    change (1/K)^R ≤ _ at bound
    rw [one_div_pow] at bound
    have h := (div_le_iff₀ (pow_pos kp R)).mp bound
    change 1 ≤ _ + K^R * targetMiss π T y
    linarith [mul_comm (targetMiss π T y) (K^R)]
  · have b : (R : ℝ)+1 ≤ (singlesRow π T (π y)).card := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge few)
    have h := (one_le_div denom).mpr b
    linarith
#print axioms point_row_budget

private theorem density {A : Type*} [Fintype A] [DecidableEq A] (S : Finset A) :
    (𝔼 a, if a ∈ S then (1 : ℝ) else 0) = (S.card : ℝ)/Fintype.card A := by
  rw [event_mean]
  simp

private theorem complement_density {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A] (S : Finset A) :
    (𝔼 a, if a ∉ S then (1 : ℝ) else 0) = 1-(S.card : ℝ)/Fintype.card A := by
  rw [event_mean]
  have eq : (univ.filter fun a => a ∉ S)=Sᶜ := by ext; simp
  rw [eq,card_compl,Nat.cast_sub (card_le_univ _)]
  field_simp

/-- The deficit of viable quotient rows is bounded by the diagonal
rows, the average number of occupied pairs divided by R+1, and the
mean uncovered fraction multiplied by K^R. -/
theorem viable_deficit (π : H →+ ZMod m) (onto : Function.Surjective π) (T : Finset H) (R : ℕ) :
    1-(viableRows π T).card/(m : ℝ) ≤ T.card/(m : ℝ) +
      (T.card : ℝ)^2/(2*(m : ℝ))/((R : ℝ)+1) +
      (Fintype.card π.ker : ℝ)^R*(1-meanCoverage π T) := by
  classical
  let V := viableRows π T
  let D := diagonalRows π T
  let q (c : ZMod m) : ℝ := (singlesRow π T c).card
  have raw := expect_le_expect (s := (univ : Finset H)) (fun y _ => point_row_budget π T R y)
  simp only [expect_add_distrib,← mul_expect,← expect_div,miss_mean] at raw
  have v := (expect_projection π onto (fun c => if c ∉ V then (1 : ℝ) else 0)).trans (complement_density V)
  have d := (expect_projection π onto (fun c => if c ∈ D then (1 : ℝ) else 0)).trans (density D)
  have proj := expect_projection π onto q
  change (𝔼 y, if π y ∉ V then (1 : ℝ) else 0) ≤ (𝔼 y, if π y ∈ D then (1 : ℝ) else 0) +
      (𝔼 y, q (π y))/((R : ℝ)+1) + _ at raw
  rw [v,d,proj,expect_eq_sum_div_card,card_univ,ZMod.card] at raw
  have dn : D.card ≤ T.card := card_image_le
  have lab : ((T.image π).card : ℝ) ≤ T.card := by exact_mod_cast (card_image_le : (T.image π).card ≤ T.card)
  have slots : (∑ c, q c) ≤ (T.card : ℝ)^2/2 := by
    have total := occupied_slot_total π T
    change 2*(∑ c, q c)+_=_ at total
    have squares : ((T.image π).card : ℝ)^2 ≤ (T.card : ℝ)^2 := by gcongr
    linarith [Nat.cast_nonneg (α:=ℝ) (T.image π).card]
  apply raw.trans
  apply add_le_add_left
  apply add_le_add
  · exact div_le_div_of_nonneg_right (by exact_mod_cast dn) (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← div_div]
    exact div_le_div_of_nonneg_right slots (by positivity)

theorem viable_lower (π : H →+ ZMod m) (onto : Function.Surjective π) (T : Finset H) :
    (viableRows π T).card/(m : ℝ) ≤ meanCoverage π T := by
  let V := viableRows π T
  have point (y : H) : targetMiss π T y ≤ if π y ∉ V then (1 : ℝ) else 0 := by
    by_cases h : π y ∈ V
    · have hit := viable_always_hits π T y h
      simp [targetMiss,hit,h]
    · simp only [h,not_false_eq_true,if_true]
      unfold targetMiss
      apply expect_le univ_nonempty
      intro i _;split <;> norm_num
  have avg := expect_le_expect (s := (univ : Finset H)) (fun y _ => point y)
  have p := (expect_projection π onto (fun c => if c ∉ V then (1 : ℝ) else 0)).trans (complement_density V)
  rw [miss_mean,p,ZMod.card] at avg
  change (V.card : ℝ)/(m : ℝ) ≤ _
  linarith
#print axioms viable_deficit
#print axioms viable_lower

theorem mean_le_one (π : H →+ ZMod m) (T : Finset H) : meanCoverage π T ≤ 1 := by
  have nn := expect_nonneg (s := (univ : Finset H)) (fun y _ => miss_nonneg π T y)
  rw [miss_mean] at nn
  linarith
#print axioms mean_le_one

end Green33RobustKernel
