import Green97DivisorPeriodCount

/-! Möbius inversion counts boards of every exact translation index. -/

namespace Green97StabilizerInversion

open Green97 Green97ToroidalBoardCount Green97RowTranslationSubgroup
open Green97TranslationFixedCount Green97DivisorPeriodCount

noncomputable section

open scoped Classical ArithmeticFunction

def exactIndex (n : ℕ) [NeZero n] (d : ℕ) : ℕ :=
  restrictedCount n (fun f ↦ (rowGroup f).index = d)

def indexDividing (n : ℕ) [NeZero n] (d : ℕ) : ℕ :=
  restrictedCount n (fun f ↦ (rowGroup f).index ∣ d)

def weight (n d : ℕ) : ℕ := numberOfSlopes (n/d) * (numToroidalQueens d * (n/d)^d)

theorem indexDividing_formula (n : ℕ) [NeZero n] (d : ℕ) (hd : d ∣ n) :
    indexDividing n d = weight n d := by
  obtain ⟨m, rfl⟩ := hd
  have hp : 0 < d*m := NeZero.pos _
  have : NeZero d := ⟨by rintro rfl; simp at hp⟩
  have : NeZero m := ⟨by rintro rfl; simp at hp⟩
  rw [indexDividing, weight, Nat.mul_div_cancel_left _ (NeZero.pos d), ← order_divisible_count d m]
  congr 1
  exact funext fun f ↦ propext (index_divides_step d m (rowGroup f))

theorem divisor_sum (n : ℕ) [NeZero n] (d : ℕ) (hd : d ≠ 0) :
    (∑ t ∈ d.divisors, exactIndex n t) = indexDividing n d := by
  let boards := Finset.univ.filter (IsToroidalQueens (n := n))
  let indexOf := fun σ ↦ (rowGroup (columns n σ)).index
  have he := Finset.sum_card_fiberwise_eq_card_filter boards d.divisors indexOf
  simpa [boards, indexOf, Finset.filter_filter, Nat.mem_divisors, hd,
    exactIndex, indexDividing, restrictedCount] using he

/-- At index `d` the stabilizer has order `n / d`; the unrestricted case of trivial
translation stabilizer is `d = n`. -/
theorem exactIndex_formula (n : ℕ) [NeZero n] (d : ℕ) (hd : d ∣ n) :
    (exactIndex n d : ℤ) =
      ∑ x ∈ d.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (weight n x.2 : ℤ) := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  refine ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f := fun t ↦ (exactIndex n t : ℤ)) (g := fun t ↦ (weight n t : ℤ))
    {t | t ∣ n} (fun _ _ hab hb ↦ hab.trans hb)).mp ?_ d hd0 hd).symm
  intro t ht htn
  norm_cast
  rw [divisor_sum n t ht.ne', indexDividing_formula n t htn]

end
end Green97StabilizerInversion
