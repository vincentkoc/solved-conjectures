import Erdos722FoldedPairIntersections
import Erdos722LocalPointReplication

/-! The intersection size for each individual pair of folded quadruple systems. -/

namespace Erdos722.FoldedSystems
open Finset OnePoint
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

theorem affine_pair_profile (t : K) : 3*overlap (∞ : OnePoint K) (↑t : OnePoint K) =
    if 3 ∣ Fintype.card K - 1 then Fintype.card K - 1 else 0 := by
  classical
  have he : row (∞ : OnePoint K) ∩ row (↑t : OnePoint K) = (fiveFamily K).filter (t ∈ ·) := by
    ext B
    rw [mem_inter,affine_intersection,mem_filter,mem_fiveFamily,and_assoc]
  rw [overlap,he]
  split_ifs with h
  · have hh := BlockRefinements.point_replication (t := 1) (k := 3) (five_design h) t
    simpa [mul_comm] using hh
  · rw [five_empty h]
    simp

private theorem choose_four_row {q b : ℕ} (h : b*4 = q.choose 3) : q.choose 4 = (q-3)*b := by
  have he := Nat.descFactorial_succ q 3
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at he
  norm_num [Nat.factorial] at he
  rw [← h] at he
  nlinarith only [he]

private theorem choose_three_row {q b : ℕ} (h : b*4 = q.choose 3) : 24*b = q*(q-1)*(q-2) := by
  have he := Nat.descFactorial_eq_factorial_mul_choose q 3
  norm_num [Nat.factorial, Nat.descFactorial, ← h] at he
  nlinarith only [he]

private theorem choose_two_five {q f : ℕ} (h : f*6 = q.choose 2) : 12*f = q*(q-1) := by
  have he := Nat.descFactorial_eq_factorial_mul_choose q 2
  norm_num [Nat.factorial, Nat.descFactorial, ← h] at he
  nlinarith only [he]

private theorem pair_arithmetic {q b f e : ℕ} (hq : 2 ≤ q) (hb : b*4 = q.choose 3)
    (hf : if 3 ∣ q-1 then f*6 = q.choose 2 else f = 0)
    (h : q*(q-1)*e+2*q.choose 4 = 2*((q+1)*b)+4*f) :
    3*e = if 3 ∣ q-1 then q-1 else q-2 := by
  rw [choose_four_row hb] at h
  by_cases h₂ : q = 2
  · subst q
    norm_num [Nat.choose] at *
    omega
  have hq' : 3 ≤ q := by omega
  have e₀ : q*(q-1)*e = 8*b+4*f := by
    have hq₃ : q-3+3 = q := by omega
    nlinarith only [h,congrArg (fun x ↦ x*b) hq₃]
  have hq₀ : 0 < q*(q-1) := Nat.mul_pos (by omega) (by omega)
  have he : q*(q-1)*(3*e) = 24*b+12*f := by
    nlinarith only [congrArg (fun n : ℕ ↦ 3*n) e₀]
  apply Nat.eq_of_mul_eq_mul_left hq₀
  rw [he,choose_three_row hb]
  split_ifs at hf ⊢ with hd
  · rw [choose_two_five hf]
    have hq₂ : q-2+1 = q-1 := by omega
    nlinarith only [congrArg (fun n ↦ q*(q-1)*n) hq₂]
  · simp [hf]

theorem finite_pair_profile {s t : K} (hst : s ≠ t) :
    3*overlap (↑s : OnePoint K) (↑t : OnePoint K) =
      if 3 ∣ Fintype.card K - 1 then Fintype.card K - 1 else Fintype.card K - 2 := by
  apply pair_arithmetic Fintype.one_lt_card (row_size (∞ : OnePoint K)) _ (intersection_equation s t hst)
  split_ifs with h
  · exact five_size h
  · rw [five_empty h,card_empty]

theorem parity_divisibility (d : ℕ) : 3 ∣ 2^d-1 ↔ Even d := by
  rw [←Nat.modEq_iff_dvd' (show 1 ≤ 2^d from Nat.one_le_two_pow), ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [show (2 : ZMod 3) = -1 by decide]
  rcases Nat.even_or_odd d with he|ho
  · simp [he,he.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr ho,ho.neg_one_pow]
    decide

/-- In even degree all pairs meet equally. In odd degree precisely the affine row
is disjoint from every other row, once the field has more than two points. -/
theorem field_pair_profiles {d : ℕ} (hd : Fintype.card K = 2^d) (t : K) :
    (3*overlap (∞ : OnePoint K) (↑t : OnePoint K) = if Even d then 2^d-1 else 0) ∧
    ∀ s : K, s ≠ t → 3*overlap (↑s : OnePoint K) (↑t : OnePoint K) =
      if Even d then 2^d-1 else 2^d-2 := by
  constructor
  · simp only [affine_pair_profile,hd,parity_divisibility]
  · intro s hs
    simp only [finite_pair_profile hs,hd,parity_divisibility]

/-- From order eight onward the labels index distinct designs on the common point set. -/
theorem rows_injective (hq : 8 ≤ Fintype.card K) : Function.Injective (row (K := K)) := by
  classical
  intro s t he
  by_contra hne
  have bound : 3*overlap s t ≤ Fintype.card K - 1 := by
    cases s with
    | infty =>
      cases t with
      | infty => exact (hne rfl).elim
      | coe t => rw [affine_pair_profile]; split_ifs <;> omega
    | coe s =>
      cases t with
      | infty =>
        have hsym : overlap (↑s : OnePoint K) ∞ = overlap (∞ : OnePoint K) (↑s) := by
          unfold overlap; rw [inter_comm]
        rw [hsym,affine_pair_profile]
        split_ifs <;> omega
      | coe t =>
        rw [finite_pair_profile (fun h ↦ hne (congrArg OnePoint.some h))]
        split_ifs <;> omega
  have hov : overlap s t = (row s).card := by rw [overlap,← he,inter_self]
  rw [hov] at bound
  have size := choose_three_row (row_size s)
  have small : 8 < Fintype.card K*(Fintype.card K-2) :=
    lt_of_lt_of_le (by decide : 8 < 8*6) (Nat.mul_le_mul hq (by omega))
  have hh := Nat.mul_lt_mul_of_pos_right small (show 0 < Fintype.card K-1 by omega)
  nlinarith only [hh,bound,size]

#print axioms rows_injective
#print axioms affine_pair_profile
#print axioms finite_pair_profile
#print axioms field_pair_profiles
end Erdos722.FoldedSystems
