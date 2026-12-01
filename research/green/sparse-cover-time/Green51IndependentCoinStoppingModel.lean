import Green51GeometricMaximumApproximation

/-! # The finite coin experiment underlying the independent waiting-time model -/

open scoped Pointwise

open Finset Green51SparseOrbitCounts
open scoped Classical BigOperators

namespace Green51SparseCoverTime

noncomputable def allSeen (M n : ℕ) : Finset (Fin M → Fin n → Bool) :=
  Fintype.piFinset (fun _ => univ.erase (fun _ => false))

theorem seen_iff {M n : ℕ} (w : Fin M → Fin n → Bool) :
    w∈allSeen M n ↔ ∀ i,∃ j,w i j=true := by
  simp only [allSeen,Fintype.mem_piFinset,mem_erase,mem_univ,and_true]
  constructor
  · intro h i
    by_contra! none
    apply h i
    funext j
    exact Bool.eq_false_of_not_eq_true (none j)
  · intro h i eq
    obtain ⟨j,hj⟩ := h i
    simp [eq] at hj

theorem coin_fraction (M n : ℕ) :
    ((allSeen M n).card:ℝ)/Fintype.card (Fin M → Fin n → Bool)=independentChance M n := by
  have size : (allSeen M n).card=(2^n-1)^M := by
    simp [allSeen,Fintype.card_piFinset,Fintype.card_fun]
  rw [size,Nat.cast_pow,Nat.cast_sub (Nat.one_le_two_pow (n:=n)),Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one,Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,←div_pow]
  unfold independentChance rate
  congr 1
  field_simp

noncomputable def independentMean (M : ℕ) : ℝ := ∑' n : ℕ,(1-independentChance M n)

theorem rate_summable : Summable rate := by
  apply (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).congr
  intro n
  simp [rate,one_div_pow]

theorem independent_summable (M : ℕ) : Summable (fun n => 1-independentChance M n) := by
  apply Summable.of_nonneg_of_le _ _ (rate_summable.mul_left (M:ℝ))
  · intro n
    apply sub_nonneg.mpr
    exact pow_le_one₀ (sub_nonneg.mpr (unit_rate n).2) (by linarith [(unit_rate n).1])
  · intro n
    linarith [(independent_bounds M n).1]

end Green51SparseCoverTime

#print axioms Green51SparseCoverTime.allSeen
#print axioms Green51SparseCoverTime.seen_iff
#print axioms Green51SparseCoverTime.coin_fraction
#print axioms Green51SparseCoverTime.independentMean
#print axioms Green51SparseCoverTime.rate_summable
#print axioms Green51SparseCoverTime.independent_summable
