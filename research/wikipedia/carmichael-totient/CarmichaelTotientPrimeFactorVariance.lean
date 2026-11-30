import CarmichaelTotientIntervalMarks

/-! # A translated second moment for the number of selected prime factors -/

open Finset
namespace CarmichaelTotient.LocalMultiplicities

noncomputable def mass (S : Finset ℕ) : ℝ := ∑ p ∈ S, (p:ℝ)⁻¹

private theorem centered_pair (A H : ℕ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) :
    (∑ i ∈ range H, (mark p (A+i+1)-(p:ℝ)⁻¹)*(mark q (A+i+1)-(q:ℝ)⁻¹)) ≤
      3 + (if p=q then H*(p:ℝ)⁻¹ else 0) := by
  let w (d : ℕ) : ℝ := (d:ℝ)⁻¹
  let F (d : ℕ) : ℝ := ∑ i ∈ range H, mark d (A+i+1)
  have noisy {d : ℕ} (dp : 0 < d) : |F d-H*w d| ≤ 1 := by
    simpa [F,w,div_eq_mul_inv] using interval_error A H dp
  have bounds {d : ℕ} (prime : d.Prime) : 0 ≤ w d ∧ w d ≤ 1 := by
    have one : (1:ℝ) ≤ d := by exact_mod_cast prime.one_le
    exact ⟨inv_nonneg.mpr (by linarith),inv_le_one_of_one_le₀ one⟩
  have bp := bounds pp
  have bq := bounds qp
  have lp : w q*(H*w p-F p) ≤ 1 := by
    have b := (abs_le.mp (noisy pp.pos)).1
    calc
      _ ≤ w q * 1 := mul_le_mul_of_nonneg_left (by linarith) bq.1
      _ ≤ 1 := by simpa using bq.2
  have lq : w p*(H*w q-F q) ≤ 1 := by
    have b := (abs_le.mp (noisy qp.pos)).1
    calc
      _ ≤ w p * 1 := mul_le_mul_of_nonneg_left (by linarith) bp.1
      _ ≤ 1 := by simpa using bp.2
  let B : ℝ := ∑ i ∈ range H, mark p (A+i+1)*mark q (A+i+1)
  have ex : (∑ i ∈ range H, (mark p (A+i+1)-w p)*(mark q (A+i+1)-w q)) =
      B-w q*F p-w p*F q+H*(w p*w q) := by
    simp only [sub_mul,mul_sub,sub_sub_eq_add_sub,sum_sub_distrib,sum_add_distrib,
      ←sum_mul,←mul_sum,sum_const,card_range,nsmul_eq_mul,B,F]
    ring
  change _ ≤ 3 + (if p=q then H*w p else 0)
  change (∑ i ∈ range H, (mark p (A+i+1)-w p)*(mark q (A+i+1)-w q)) ≤ _
  rw [ex]
  by_cases e : p=q
  · subst q
    have same : B = F p := by
      apply sum_congr rfl
      intro i hi
      simp [mark]
    rw [same,if_pos rfl]
    have up := (abs_le.mp (noisy pp.pos)).2
    nlinarith only [up,lp,lq,mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (sq_nonneg (w p))]
  · have same : B = F (p*q) := by
      apply sum_congr rfl
      intro i hi
      exact mark_pair ((Nat.coprime_primes pp qp).mpr e) _
    rw [same,if_neg e,add_zero]
    have up := (abs_le.mp (noisy (Nat.mul_pos pp.pos qp.pos))).2
    have mult : w (p*q)=w p*w q := by simp [w,mul_comm]
    rw [mult] at up
    linarith only [up,lp,lq]

theorem variance (A H : ℕ) (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) :
    (∑ i ∈ range H, (((hits S (A+i+1)).card:ℝ)-mass S)^2) ≤
      H*mass S+3*(S.card:ℝ)^2 := by
  classical
  let W (i p : ℕ) := mark p (A+i+1)-(p:ℝ)⁻¹
  have id (i : ℕ) : ((hits S (A+i+1)).card:ℝ)-mass S = ∑ p ∈ S, W i p := by
    simp [hits,mass,W,mark,sum_sub_distrib]
  have loc := sum_le_sum (s:=S) (fun p hp ↦ sum_le_sum (s:=S)
    (fun q hq ↦ centered_pair A H (pr p hp) (pr q hq)))
  have swap (f : ℕ → ℕ → ℕ → ℝ) :
      (∑ p ∈ S, ∑ q ∈ S, ∑ i ∈ range H, f i p q) =
        ∑ i ∈ range H, ∑ p ∈ S, ∑ q ∈ S, f i p q := by
    simp_rw [sum_comm (s:=S) (t:=range H)]
  rw [swap] at loc
  have rhs : (∑ p ∈ S, ∑ q ∈ S, (3 + if p=q then (H:ℝ)*(p:ℝ)⁻¹ else 0)) =
      H*mass S+3*(S.card:ℝ)^2 := by
    simp [sum_add_distrib,mass,mul_sum]
    ring
  rw [←rhs]
  simpa only [id,pow_two,sum_mul,mul_sum,W,mul_comm] using loc

end CarmichaelTotient.LocalMultiplicities

#print axioms CarmichaelTotient.LocalMultiplicities.variance
