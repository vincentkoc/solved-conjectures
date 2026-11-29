import CunninghamProductExponentialMoments
import CunninghamFiniteTransforms

/-! For independent centered steps with absolute size at most one half,
the even Taylor remainder decays geometrically at fixed total variance. -/
namespace CunninghamChain.OrbitMoments
open Finset Real
open scoped Classical
noncomputable section

theorem product_even_bound {Q : Type*} {A : Q→Type*} [Fintype Q] [∀ q,Fintype (A q)]
    (w Y : (q : Q)→A q→ℝ) (wp : ∀ q a,0≤w q a) (one : ∀ q,∑ a,w q a=1)
    (zero : ∀ q,∑ a,w q a*Y q a=0) (small : ∀ q a,|Y q a|≤1/2) (K : ℕ) :
    moment (fun ω : (q : Q)→A q => ∏ q,w q (ω q)) (fun ω => ∑ q,Y q (ω q)) (2*K) /
      ((2*K).factorial:ℝ) ≤ (1/2:ℝ)^(2*K)*(2*exp (4*∑ q,moment (w q) (Y q) 2)) := by
  let W (ω : (q : Q)→A q) := ∏ q,w q (ω q)
  let S (ω : (q : Q)→A q) := ∑ q,Y q (ω q)
  let V := ∑ q,moment (w q) (Y q) 2
  let f : ℝ := (1/2:ℝ)^(2*K)
  have point (ω) : (S ω)^(2*K)/((2*K).factorial:ℝ)≤f*(exp (2*S ω)+exp ((-2)*S ω)) := by
    have e := even_term_le (2*S ω) K
    have h := mul_le_mul_of_nonneg_left e (by dsimp [f];positivity : 0≤f)
    have cancel : f*(2:ℝ)^(2*K)=1 := by dsimp [f];rw [←mul_pow];norm_num
    rw [mul_pow,←mul_div_assoc,←mul_assoc,cancel,one_mul,←neg_mul] at h
    exact h
  have combined :
      moment W S (2*K)/((2*K).factorial:ℝ)≤f*(productAverage w (fun ω => exp (2*S ω))+
        productAverage w (fun ω => exp ((-2)*S ω))) := by
    simp only [moment,sum_div,productAverage,←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro ω _
    have wn : 0≤W ω := prod_nonneg fun q _ => wp q (ω q)
    rw [mul_div_assoc]
    apply (mul_le_mul_of_nonneg_left (point ω) wn).trans_eq
    dsimp [W]
    ring
  have plus := product_mgf_bound w Y wp one zero 2 (fun q a => by rw [abs_mul];norm_num;linarith [small q a])
  have minus := product_mgf_bound w Y wp one zero (-2) (fun q a => by rw [abs_mul];norm_num;linarith [small q a])
  change moment W S (2*K)/_≤f*(2*exp (4*V))
  apply combined.trans
  apply mul_le_mul_of_nonneg_left _ (by dsimp [f];positivity)
  change productAverage w (fun ω => exp (2*S ω))≤exp ((2:ℝ)^2*V) at plus
  change productAverage w (fun ω => exp ((-2)*S ω))≤exp ((-2:ℝ)^2*V) at minus
  rw [show (2:ℝ)^2=4 by norm_num] at plus
  rw [show (-2:ℝ)^2=4 by norm_num] at minus
  linarith

#print axioms product_even_bound
end
end CunninghamChain.OrbitMoments
