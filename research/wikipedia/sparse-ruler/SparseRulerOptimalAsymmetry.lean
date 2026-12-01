import SparseRulerWichmannDistances

/-! Every sufficiently large maximal complete ruler has many unpaired marks about every center. -/
namespace SparseRuler.ReflectionBounds

theorem maximal_length {g : List ℕ} (h : IsMaximal g) (large : 14 ≤ g.length) :
    (g.length+1)^2 ≤ 3*g.sum := by
  let r := (g.length-2)/6
  let e := (g.length-2)%6
  have hr : 2 ≤ r := by dsimp [r]; omega
  have he : e < 6 := Nat.mod_lt _ (by decide)
  have len : (wichmannGaps r (2*r+e)).length = g.length := by
    rw [wichmannGaps_length]
    dsimp [r,e]
    omega
  have hsum := h.2 _ (wichmann_complete r (2*r+e) (by omega)) len
  have bench := wichmann_length_scale r e hr he
  rw [len] at bench
  omega

theorem maximal_overlap {g : List ℕ} (h : IsMaximal g) (large : 14 ≤ g.length) (axis : ℕ) :
    3*(core (marks g) axis).card^2+6 ≤ 2*(marks g).card^2+3*(core (marks g) axis).card := by
  have hc : (marks g).card ≤ g.length+1 :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  exact reflected_fraction h.1 ((Nat.pow_le_pow_left hc 2).trans (maximal_length h large)) axis

theorem optimal_unpaired {g : List ℕ} (h : IsOptimal g) (large : 14 ≤ g.length) (axis : ℕ) :
    (1-Real.sqrt ((2 : ℝ)/3))*(marks g).card-1/2 <
      (((marks g) \ core (marks g) axis).card : ℝ) := by
  let m : ℝ := (marks g).card
  let k : ℝ := (core (marks g) axis).card
  let q := Real.sqrt ((2 : ℝ)/3)
  have sq : q^2=(2 : ℝ)/3 := Real.sq_sqrt (by norm_num)
  have nonneg : 0 ≤ q*m := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  have bound : 3*k^2+6 ≤ 2*m^2+3*k := by dsimp [k,m]; exact_mod_cast maximal_overlap h.2 large axis
  have left : (k-1/2)^2 < (q*m)^2 := by
    rw [mul_pow,sq]
    nlinarith
  have strict : k-1/2 < q*m := by
    by_contra! ge
    have := mul_self_le_mul_self nonneg ge
    nlinarith [sq_nonneg k]
  have card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
    (fun a => a ≤ axis ∧ axis-a ∈ marks g) (marks g))
  have exactCard : (((marks g) \ core (marks g) axis).card : ℝ)+k=m := by dsimp [k,m]; exact_mod_cast card
  change (1-q)*m-1/2 < _
  linarith

theorem eriksson_scale {g : List ℕ} (h : IsComplete g)
    (efficient : 25*(marks g).card^2 ≤ 73*g.sum) (axis : ℕ) :
    73*(core (marks g) axis).card^2+146 ≤ 46*(marks g).card^2+73*(core (marks g) axis).card := by
  have hb := quadratic_budget h axis
  omega

#print axioms SparseRuler.ReflectionBounds.maximal_length
#print axioms SparseRuler.ReflectionBounds.maximal_overlap
#print axioms SparseRuler.ReflectionBounds.optimal_unpaired
#print axioms SparseRuler.ReflectionBounds.eriksson_scale
end SparseRuler.ReflectionBounds
