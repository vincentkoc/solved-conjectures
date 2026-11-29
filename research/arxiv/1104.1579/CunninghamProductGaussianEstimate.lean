import CunninghamLocalGaussianEstimate
import CunninghamPrimeProductModel

/-! Gaussian comparison for a finite product of centered, bounded local
laws. The error is controlled by the largest step times total variance. -/
namespace CunninghamChain.OrbitMoments
open Finset
open scoped Classical
noncomputable section

theorem product_difference {Q : Type*} (s : Finset Q) (f g : Q→ℂ)
    (hf : ∀ q∈s,‖f q‖≤1) (hg : ∀ q∈s,‖g q‖≤1) :
    ‖∏ q∈s,f q-∏ q∈s,g q‖≤∑ q∈s,‖f q-g q‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s h ih =>
    have le := ih (fun r hr => hf r (mem_insert_of_mem hr)) (fun r hr => hg r (mem_insert_of_mem hr))
    let F := ∏ r∈s,f r
    let G := ∏ r∈s,g r
    have gu : ‖G‖≤1 := by
      dsimp [G]
      rw [norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) (fun r hr => hg r (mem_insert_of_mem hr))
    have a := mul_le_mul (hf q (mem_insert_self ..)) le (norm_nonneg _) zero_le_one
    have b := mul_le_mul_of_nonneg_left gu (norm_nonneg (f q-g q))
    simp only [one_mul,mul_one] at a b
    rw [prod_insert h,prod_insert h,sum_insert h]
    change ‖f q*F-g q*G‖≤_
    rw [show f q*F-g q*G=f q*(F-G)+(f q-g q)*G by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul]
    linarith

theorem product_gaussian {Q : Type*} {A : Q→Type*} [Fintype Q] [∀ q,Fintype (A q)]
    (tay : ImaginaryTaylor) (w Y : (q : Q)→A q→ℝ) (wp : ∀ q a,0≤w q a)
    (one : ∀ q,∑ a,w q a=1) (zero : ∀ q,∑ a,w q a*Y q a=0) {δ : ℝ}
    (dn : 0≤δ) (du : δ≤1) (bound : ∀ q a,|Y q a|≤δ) :
    ‖transform (fun ω : (q : Q)→A q => ∏ q,w q (ω q)) (fun ω => ∑ q,Y q (ω q))-
      (Real.exp (-(∑ q,moment (w q) (Y q) 2)/2):ℂ)‖≤2*δ*(∑ q,moment (w q) (Y q) 2) := by
  let v (q : Q) := moment (w q) (Y q) 2
  let G (q : Q) : ℂ := (Real.exp (-v q/2):ℂ)
  have gnorm (q : Q) : ‖G q‖≤1 := by
    have vn : 0≤v q := sum_nonneg fun a _ => mul_nonneg (wp q a) (sq_nonneg _)
    simp only [G,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    linarith
  have pt (ω : (q : Q)→A q) : phase (∑ q,Y q (ω q))=∏ q,phase (Y q (ω q)) := by
    simp [phase,Complex.ofReal_sum,mul_sum,Complex.exp_sum]
  have factor : transform (fun ω : (q : Q)→A q => ∏ q,w q (ω q)) (fun ω => ∑ q,Y q (ω q))=
      ∏ q,transform (w q) (Y q) := by
    simp only [transform,pt,Complex.ofReal_prod]
    exact average_product (fun q a => (w q a:ℂ)) (fun q a => phase (Y q a))
  have gaussian : (Real.exp (-(∑ q,v q)/2):ℂ)=∏ q,G q := by
    simp only [G,←Complex.ofReal_prod,←Real.exp_sum,←sum_div,sum_neg_distrib]
  rw [factor,gaussian,mul_sum]
  apply (product_difference univ _ G (fun q _ => transform_norm _ _ (wp q) (one q)) (fun q _ => gnorm q)).trans
  exact sum_le_sum fun q _ => transform_gaussian tay _ _ (wp q) (one q) (zero q) dn du (bound q)

#print axioms product_gaussian
end
end CunninghamChain.OrbitMoments
