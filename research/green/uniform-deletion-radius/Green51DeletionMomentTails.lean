import Green51FifthMatchingMoment

/-! # A common fifth-moment bound for all possible deletions -/

open scoped Pointwise

open Finset Green53BasisHoles Green51BalancedOmissions Green51UniformSliceSpectrum Green51SlicePoissonHistogram
namespace Green51HereditaryEditRadius
open scoped Classical Pointwise

theorem fifth_mean {n s K : ℕ} (room : s≤2^n) (large : 10≤ s) (mass : s^2≤2*K*2^n) :
    finite_mean (fun A : ↥(slice n s) => (fifth A.val:ℝ)) ≤ (2:ℝ)^n*moment_constant K := by
  let Z := (univ : Finset (Cube n)).erase 0
  have exchange : finite_mean (fun A : ↥(slice n s) => (fifth A.val:ℝ)) =
      ∑ d∈Z,finite_mean (fun A : ↥(slice n s) => (weight A.val d:ℝ)^5) := by
    unfold finite_mean fifth
    push_cast
    rw [sum_comm,sum_div]
  rw [exchange]
  have h := sum_le_sum (s:=Z) (fun z hz => mean_row_fifth room large mass (mem_erase.mp hz).1)
  have sz : Z.card≤2^n := (card_le_univ _).trans_eq (by simp [Cube,Fintype.card_pi])
  simp only [sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (by positivity))

noncomputable def moment_failures (n s H : ℕ) (η : ℝ) :=
  (slice n s).filter fun A => η^4*(s:ℝ)^4 ≤ (H:ℝ)^2*(fifth A:ℝ)

theorem moment_tail {n s K : ℕ} (H : ℕ) {η : ℝ} (eta : 0<η) (room : s≤2^n)
    (large : 10≤ s) (mass : s^2≤2*K*2^n) :
    ((moment_failures n s H η).card:ℝ)/((2^n).choose s:ℝ) ≤
      (H:ℝ)^2*(2:ℝ)^n*(moment_constant K:ℝ)/(η^4*(s:ℝ)^4) := by
  classical
  let S := slice n s
  let E := moment_failures n s H η
  have a := fifth_mean room large mass
  have e := slice_event_mean (n:=n) (s:=s) (fun A => η^4*(s:ℝ)^4 ≤ (H:ℝ)^2*(fifth A:ℝ))
  have c : Fintype.card (Cube n)=2^n := by simp [Cube,Fintype.card_pi]
  rw [c] at e
  change event_mean _=((moment_failures n s H η).card:ℝ)/((2^n).choose s:ℝ) at e
  rw [←e,le_div_iff₀ (by positivity)]
  have p (A : ↥S) : (if η^4*(s:ℝ)^4 ≤ (H:ℝ)^2*(fifth A.val:ℝ) then (1:ℝ) else 0)*(η^4*s^4) ≤
      (H:ℝ)^2*(fifth A.val:ℝ) := by split_ifs with h <;> simp_all <;> positivity
  have q := sum_le_sum (s:=univ) (fun A _ => p A)
  rw [←sum_mul,←mul_sum] at q
  have div := div_le_div_of_nonneg_right q (show (0:ℝ)≤Fintype.card ↥S by positivity)
  rw [mul_div_right_comm,mul_div_assoc] at div
  have left := mul_le_mul_of_nonneg_left a (sq_nonneg (H:ℝ))
  unfold finite_mean at left
  unfold event_mean finite_mean
  convert div.trans left using 1 <;> ring

end Green51HereditaryEditRadius

#print axioms Green51HereditaryEditRadius.fifth_mean
#print axioms Green51HereditaryEditRadius.moment_failures
#print axioms Green51HereditaryEditRadius.moment_tail
