import CunninghamPrimeProductModel

/-! Exponential moments of independent centered bounded coordinates. The
bound at each fixed transform parameter is uniform after normalization. -/
namespace CunninghamChain.OrbitMoments
open Finset Real
open scoped Classical
noncomputable section

theorem local_mgf_bound {A : Type*} [Fintype A] (w Y : A→ℝ) (wp : ∀ a,0≤w a)
    (one : ∑ a,w a=1) (zero : ∑ a,w a*Y a=0) (t : ℝ) (small : ∀ a,|t*Y a|≤1) :
    ∑ a,w a*exp (t*Y a) ≤ exp (t^2*(∑ a,w a*(Y a)^2)) := by
  have le (a : A) : exp (t*Y a) ≤ 1+t*Y a+t^2*(Y a)^2 := by
    have h := (abs_le.mp (abs_exp_sub_one_sub_id_le (small a))).2
    nlinarith only [h]
  calc
    _ ≤ ∑ a,(w a+t*(w a*Y a)+t^2*(w a*(Y a)^2)) := sum_le_sum fun a _ => by
      apply (mul_le_mul_of_nonneg_left (le a) (wp a)).trans_eq
      ring
    _ = 1+t^2*(∑ a,w a*(Y a)^2) := by simp only [sum_add_distrib,←mul_sum,one,zero,mul_zero,add_zero]
    _ ≤ _ := by simpa only [add_comm] using add_one_le_exp (t^2*(∑ a,w a*(Y a)^2))

theorem product_mgf_bound {Q : Type*} {A : Q→Type*} [Fintype Q] [∀ q,Fintype (A q)]
    (w Y : (q : Q)→A q→ℝ) (wp : ∀ q a,0≤w q a) (one : ∀ q,∑ a,w q a=1)
    (zero : ∀ q,∑ a,w q a*Y q a=0) (t : ℝ) (small : ∀ q a,|t*Y q a|≤1) :
    productAverage w (fun ω => exp (t*∑ q,Y q (ω q))) ≤ exp (t^2*(∑ q,∑ a,w q a*(Y q a)^2)) := by
  have eq (ω : (q : Q)→A q) : exp (t*∑ q,Y q (ω q))=∏ q,exp (t*Y q (ω q)) := by rw [mul_sum,exp_sum]
  simp_rw [eq]
  rw [average_product w (fun q a => exp (t*Y q a)),mul_sum,exp_sum]
  exact prod_le_prod (fun q _ => sum_nonneg fun a _ => mul_nonneg (wp q a) (exp_nonneg _))
    (fun q _ => local_mgf_bound (w q) (Y q) (wp q) (one q) (zero q) t (small q))

theorem even_term_le (u : ℝ) (k : ℕ) :
    u^(2*k)/((2*k).factorial:ℝ) ≤ exp u+exp (-u) := by
  have h := pow_div_factorial_le_exp |u| (abs_nonneg u) (2*k)
  rw [(even_two_mul k).pow_abs] at h
  by_cases p : 0≤u
  · rw [abs_of_nonneg p] at h;linarith [exp_pos (-u)]
  · rw [abs_of_neg (by linarith : u<0)] at h;linarith [exp_pos u]

#print axioms product_mgf_bound
#print axioms even_term_le
end
end CunninghamChain.OrbitMoments
