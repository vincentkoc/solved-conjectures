import Mathlib

/-! # Signs and multiplicities of the diameter polynomial -/

open Finset
namespace Green51DiametricSpectrum

def weight (r d s : ℕ) : ℝ :=
  (-1:ℝ)^(r + d + s) * ∏ j ∈ range d, (2 * (s:ℝ) - 2 * r - 2 * j - 1)

theorem weight_succ (r d s : ℕ) :
    weight r (d + 1) s = (2 * (r:ℝ) + 2 * d + 1 - 2 * s) * weight r d s := by
  rw [weight, weight, prod_range_succ, show r + (d + 1) + s = (r + d + s) + 1 by omega, pow_succ]
  ring

theorem weight_middle (r d s : ℕ) (low : r ≤ s) (high : s ≤ r + d) : 0 < weight r d s := by
  induction d generalizing s with
  | zero =>
    have eq : s = r := by omega
    simp only [eq, weight, add_zero, prod_range_zero, mul_one, ← Nat.two_mul, pow_mul]
    norm_num
  | succ d ih =>
    by_cases prev : s ≤ r + d
    · rw [weight_succ]
      have bound : (s:ℝ) ≤ r + d := by exact_mod_cast prev
      exact mul_pos (by linarith) (ih s low prev)
    · have eq : s = r + (d + 1) := by omega
      rw [eq, weight, ← Nat.two_mul, pow_mul]
      norm_num only [even_two, Even.neg_pow, one_pow, one_mul]
      apply prod_pos
      intro j hj
      push_cast
      have le : (j:ℝ) ≤ d := by exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp hj))
      linarith

theorem weight_outer (r d s : ℕ) (low : s ≤ r) :
    weight r d s * weight r d (2 * r + d + 1 - s) < 0 := by
  let t := 2 * r + d + 1 - s
  have st : s + t = 2 * r + d + 1 := by dsimp [t]; omega
  let X := ∏ j ∈ range d, (2 * (r:ℝ) + 2 * j + 1 - 2 * s)
  let Y := ∏ j ∈ range d, (2 * (t:ℝ) - 2 * r - 2 * j - 1)
  have Xpos : 0 < X := by
    apply prod_pos
    intro j _
    have le : (s:ℝ) ≤ r := by exact_mod_cast low
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have Ypos : 0 < Y := by
    apply prod_pos
    intro j hj
    have l : (r:ℝ) + d + 1 ≤ t := by exact_mod_cast (show r + d + 1 ≤ t by omega)
    have u : (j:ℝ) ≤ d := by exact_mod_cast (Nat.le_of_lt (mem_range.mp hj))
    linarith
  have rev : ∏ j ∈ range d, (2 * (s:ℝ) - 2 * r - 2 * j - 1) = (-1:ℝ)^d * X := by
    unfold X
    have each (j : ℕ) : 2 * (s:ℝ) - 2 * r - 2 * j - 1 =
        (-1:ℝ) * (2 * (r:ℝ) + 2 * j + 1 - 2 * s) := by ring
    simp_rw [each]
    rw [prod_mul_distrib]
    simp
  have sign : ((-1:ℝ)^(r + d + s)) * (-1:ℝ)^d * (-1:ℝ)^(r + d + t) = -1 := by
    rw [←pow_add, ←pow_add, show r + d + s + d + (r + d + t) = 2 * (2 * r + 2 * d) + 1 by omega, pow_succ, pow_mul]
    norm_num
  change weight r d s * weight r d t < 0
  rw [weight, weight, rev]
  change _ * (_ * X) * (_ * Y) < 0
  calc
    _ = (((-1:ℝ)^(r + d + s)) * (-1:ℝ)^d * (-1:ℝ)^(r + d + t)) * (X * Y) := by ring
    _ < 0 := by rw [sign]; nlinarith only [mul_pos Xpos Ypos]


/-- At most a ball's worth of Walsh modes have nonpositive eigenvalue. -/
theorem nonpositive_count (r d : ℕ) :
    let n := 2 * r + d + 1
    (univ.filter (fun S : Finset (Fin n) => weight r d S.card ≤ 0)).card ≤
      ∑ i ∈ range (r + 1), n.choose i := by
  classical
  let n := 2 * r + d + 1
  let bad := univ.filter fun S : Finset (Fin n) => weight r d S.card ≤ 0
  let small := univ.filter fun S : Finset (Fin n) => S.card ≤ r
  let fold (S : Finset (Fin n)) := if S.card ≤ r then S else Sᶜ
  have level (S : Finset (Fin n)) (h : S ∈ bad) : weight r d S.card ≤ 0 := (mem_filter.mp h).2
  have maps : Set.MapsTo fold (bad : Set (Finset (Fin n))) small := by
    intro S h
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_cases lo : S.card ≤ r
    · simpa [fold, lo] using lo
    have high : r + d < S.card := by
      by_contra! middle
      exact (weight_middle r d S.card (by omega) middle).not_ge (level S h)
    simp only [fold, if_neg lo, card_compl, Fintype.card_fin]
    dsimp [n] at *
    omega
  have opposite (S T : Finset (Fin n)) (hs : S ∈ bad) (ht : T ∈ bad) (low : S.card ≤ r)
      (same : S = Tᶜ) : False := by
    have comp : Sᶜ = T := by simp [same]
    have sizes : T.card = n - S.card := by rw [←comp, card_compl, Fintype.card_fin]
    have neg := weight_outer r d S.card low
    change weight r d S.card * weight r d (n - S.card) < 0 at neg
    rw [← sizes] at neg
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (level S hs) (level T ht))) neg
  have inj : (bad : Set (Finset (Fin n))).InjOn fold := by
    intro S hs T ht eq
    by_cases ls : S.card ≤ r <;> by_cases lt : T.card ≤ r
    · simpa [fold, ls, lt] using eq
    · exact (opposite S T hs ht ls (by simpa [fold, ls, lt] using eq)).elim
    · exact (opposite T S ht hs lt (by simpa [fold, ls, lt] using eq.symm)).elim
    · simpa [fold, ls, lt] using eq
  have lift := card_le_card_of_injOn fold maps inj
  suffices count : small.card = ∑ i ∈ range (r + 1), n.choose i by
    exact lift.trans_eq count
  have layer (i : ℕ) : (univ.filter (fun S : Finset (Fin n) => S.card = i)).card = n.choose i := by
    have eq : univ.filter (fun S : Finset (Fin n) => S.card = i) = (univ : Finset (Fin n)).powersetCard i := by ext S; simp
    simp [eq]
  simp_rw [←layer, sum_card_fiberwise_eq_card_filter]
  simp only [small, mem_range, Nat.lt_succ_iff]

end Green51DiametricSpectrum

#print axioms Green51DiametricSpectrum.weight
#print axioms Green51DiametricSpectrum.weight_succ
#print axioms Green51DiametricSpectrum.weight_middle
#print axioms Green51DiametricSpectrum.weight_outer
#print axioms Green51DiametricSpectrum.nonpositive_count
