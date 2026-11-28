import Green33KernelRowBudgets
import Green33GrowingSlideVariance
open Finset Green33SlideFloor Green33SlideProfile Green33LayerSlides
open scoped Pointwise BigOperators
namespace Green33KernelLaw

private theorem average_event {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (𝔼 a, if p a then (1 : ℝ) else 0) = ((univ.filter p).card : ℝ)/Fintype.card α := by
  rw [expect_eq_sum_div_card,card_filter,card_univ]
  simp

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ+}
noncomputable def mixedMean (π : H →+ ZMod m) (B : Finset H) : ℝ :=
  𝔼 h, ((crossSet π (displaced π B h)).card : ℝ)/Fintype.card H

/-- Exact mixed coverage for an injectively projected set, averaged
over physical targets. -/
theorem mixed_mean_product (π : H →+ ZMod m) (B : Finset H) (one : Set.InjOn π B) :
    mixedMean π B = 1 - 𝔼 y : H,
      (1 - 1/(Fintype.card π.ker : ℝ))^(singlesRow π B (π y)).card := by
  classical
  let X (h : ZMod m → π.ker) := crossSet π (displaced π B h)
  let miss (h : ZMod m → π.ker) (y : H) : ℝ := if y ∉ X h then 1 else 0
  have col (h : ZMod m → π.ker) : (𝔼 y, miss h y) = 1 - ((X h).card : ℝ)/Fintype.card H := by
    change (𝔼 y, if y ∉ X h then (1 : ℝ) else 0) = _
    rw [average_event]
    have eq : (univ.filter fun y => y ∉ X h) = (X h)ᶜ := by ext; simp
    rw [eq,card_compl,Nat.cast_sub (card_le_univ _)]
    field_simp
  have row (y : H) : (𝔼 h, miss h y) = (1 - 1/(Fintype.card π.ker : ℝ))^(singlesRow π B (π y)).card := by
    change (𝔼 h, if y ∉ X h then (1 : ℝ) else 0) = _
    rw [average_event]
    simpa only [X,Fintype.card_fun,ZMod.card,Nat.cast_pow] using singles_miss π B one y
  have both := expect_comm (univ : Finset (ZMod m → π.ker)) (univ : Finset H) miss
  simp_rw [col,row] at both
  rw [expect_sub_distrib,Fintype.expect_const] at both
  change (𝔼 h, ((X h).card : ℝ)/Fintype.card H) = _
  linarith
#print axioms mixed_mean_product

omit [DecidableEq H] in
/-- A uniform physical target has uniform quotient label. -/
theorem expect_projection (π : H →+ ZMod m) (onto : Function.Surjective π) (f : ZMod m → ℝ) :
    (𝔼 y : H, f (π y)) = 𝔼 c : ZMod m, f c := by
  let s := Function.surjInv onto
  have right := Function.rightInverse_surjInv onto
  let E := sectionCoordinates π s right
  have same (p : ZMod m × π.ker) : f p.1 = f (π (E p)) := by
    change f p.1 = f (π (s p.1+(p.2 : H)))
    rw [map_add,right,AddMonoidHom.mem_ker.mp p.2.property,add_zero]
  rw [← Fintype.expect_equiv E (fun p => f p.1) (fun y => f (π y)) same]
  rw [← univ_product_univ,expect_product]
  simp

theorem mixed_row_mean (π : H →+ ZMod m) (onto : Function.Surjective π) (B : Finset H)
    (one : Set.InjOn π B) :
    mixedMean π B = 1 - 𝔼 c : ZMod m,
      (1 - 1/(Fintype.card π.ker : ℝ))^(singlesRow π B c).card := by
  rw [mixed_mean_product π B one]
  congr 1
  exact expect_projection π onto (fun c => (1 - 1/(Fintype.card π.ker : ℝ))^(singlesRow π B c).card)
#print axioms mixed_row_mean


noncomputable def omittedPairs (T B : Finset H) : ℝ :=
  (((T.card+1).choose 2 : ℕ) : ℝ) - (B.card.choose 2 : ℝ)

omit [Fintype H] in
theorem covered_comparison (π : H →+ ZMod m) (T B : Finset H) (inc : B ⊆ T)
    (one : Set.InjOn π B) (h : ZMod m → π.ker) :
    let Y := displaced π T h + displaced π T h
    let X := crossSet π (displaced π B h)
    X.card ≤ Y.card ∧ (Y.card : ℝ) ≤ X.card + omittedPairs T B := by
  let S := displaced π B h
  let A := displaced π T h
  have sub : S ⊆ A := image_subset_image inc
  have keep (a : H) : π (a + (h (π a) : H)) = π a :=
    (π.map_add ..).trans (by rw [AddMonoidHom.mem_ker.mp (h _).property,add_zero])
  have inj : Set.InjOn π S := by
    intro u hu v hv eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    rw [keep,keep] at eq
    rw [one ha hb eq]
  constructor
  · apply card_le_card
    intro y hy
    obtain ⟨⟨a,b⟩,inside,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp inside).1
    exact add_mem_add (sub ha) (sub hb)
  · have loss := missing_pair_budget π A S sub inj
    have eqA : A.card=T.card := displaced_card π T h
    have eqS : S.card=B.card := displaced_card π B h
    rw [eqA,eqS] at loss
    have r : ((A+A).card : ℝ) + (B.card.choose 2 : ℝ) ≤ (crossSet π S).card + ((T.card+1).choose 2 : ℝ) := by exact_mod_cast loss
    change ((A+A).card : ℝ) ≤ _ + _
    unfold omittedPairs
    linarith
#print axioms covered_comparison

theorem mean_comparison (π : H →+ ZMod m) (T B : Finset H) (inc : B ⊆ T)
    (one : Set.InjOn π B) :
    mixedMean π B ≤ meanCoverage π T ∧
    meanCoverage π T ≤ mixedMean π B + omittedPairs T B/Fintype.card H := by
  let X (h : ZMod m → π.ker) := crossSet π (displaced π B h)
  let M : ℝ := Fintype.card H
  have mp : 0 < M := by dsimp [M]; positivity
  rw [← mean_expect]
  constructor
  · apply expect_le_expect
    intro h _
    apply div_le_div_of_nonneg_right _ mp.le
    exact_mod_cast (covered_comparison π T B inc one h).1
  · change _ ≤ (𝔼 h, ((X h).card : ℝ)/M) + omittedPairs T B/M
    rw [← Fintype.expect_const (ι := ZMod m → π.ker) (omittedPairs T B/M),← expect_add_distrib]
    apply expect_le_expect
    intro h _
    change ((displaced π T h+displaced π T h).card : ℝ)/M ≤ _/M+_/M
    rw [← add_div]
    exact div_le_div_of_nonneg_right (covered_comparison π T B inc one h).2 mp.le
#print axioms mean_comparison

end Green33KernelLaw
