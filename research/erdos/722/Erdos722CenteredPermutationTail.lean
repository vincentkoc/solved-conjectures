import Erdos722OneSidedPermutationTail

/-! A finite lower-tail bound using the row variances and a bounded positive exponent. -/
namespace Erdos722.BlockRefinements
open Finset Real
noncomputable section

theorem exp_le_centered_quadratic {x u : ℝ} (hu : 0≤u) (hx : x≤u) :
    exp x≤1+x+exp u*x^2 := by
  have one : 1≤exp u := one_le_exp hu
  have sq := mul_le_mul_of_nonneg_right one (sq_nonneg x)
  by_cases lo : x< -1
  · have b : exp x≤1 := exp_le_one_iff.mpr (by linarith)
    have pos := mul_nonneg (show 0≤ -x by linarith) (show 0≤ -1-x by linarith)
    nlinarith only [b,pos,sq]
  by_cases hi : x≤1
  · have near := abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨by linarith,hi⟩)
    linarith only [(abs_le.mp near).2,sq]
  · have large : 1≤x^2 := by nlinarith only [sq_nonneg (x-1),not_le.mp hi]
    have e := mul_le_mul_of_nonneg_left large (exp_pos u).le
    linarith only [exp_le_exp.mpr hx,e,not_le.mp hi]

theorem centered_row_moment {G : Type*} [Fintype G] (f : G→ℝ) {s μ K u : ℝ}
    (ss : 0≤s) (hu : 0≤u) (limit : s*μ≤u) (nz : ∀ g,0≤f g)
    (mean : (∑ g,f g)=Fintype.card G*μ) (var : (∑ g,(f g-μ)^2)≤K*(Fintype.card G*μ)) :
    (∑ g,exp (s*(μ-f g)))≤Fintype.card G*exp (s^2*exp u*K*μ) := by
  have term (g : G) : exp (s*(μ-f g))≤1+(s*μ-s*f g)+(s^2*exp u)*(f g-μ)^2 := by
    have h := exp_le_centered_quadratic hu ((mul_le_mul_of_nonneg_left (sub_le_self μ (nz g)) ss).trans limit)
    exact h.trans_eq (by ring)
  have b := sum_le_sum (s:=(univ:Finset G)) (fun g _ => term g)
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one,mean] at b
  have v := mul_le_mul_of_nonneg_left var (mul_nonneg (sq_nonneg s) (exp_pos u).le)
  apply b.trans
  calc _ ≤ (Fintype.card G:ℝ)*(1+s^2*exp u*K*μ) := by linarith only [v]
       _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (s^2*exp u*K*μ)])
         (Nat.cast_nonneg _)

theorem centered_product_tail {J G : Type*} [Fintype J] [DecidableEq J] [Fintype G]
    (f : J→G→ℝ) (μ : J→ℝ) {s K u δ : ℝ} (ss : 0≤s) (hu : 0≤u)
    (limit : ∀ j,s*μ j≤u) (nz : ∀ j g,0≤f j g) (mean : ∀ j,(∑ g,f j g)=Fintype.card G*μ j)
    (var : ∀ j,(∑ g,(f j g-μ j)^2)≤K*(Fintype.card G*μ j))
    (W : Finset (J→G)) (small : ∀ w∈W,(∑ j,f j (w j))≤(∑ j,μ j)-δ) :
    (W.card:ℝ)≤Fintype.card (J→G)*exp (-s*δ+s^2*exp u*K*(∑ j,μ j)) := by
  classical
  let Z (w : J→G) := ∏ j,exp (s*(μ j-f j (w j)))
  have lo (w : J→G) (hw : w∈W) : exp (s*δ)≤Z w := by
    dsimp only [Z]
    rw [←Real.exp_sum,←mul_sum,sum_sub_distrib]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [small w hw]) ss)
  have hi : (∑ w,Z w)≤Fintype.card (J→G)*exp (s^2*exp u*K*(∑ j,μ j)) := by
    dsimp only [Z]
    rw [←Fintype.prod_sum (fun j (g : G) => exp (s*(μ j-f j g)))]
    calc _ ≤ ∏ j : J,(Fintype.card G:ℝ)*exp (s^2*exp u*K*μ j) := prod_le_prod
           (fun j _ => sum_nonneg fun g _ => (exp_pos _).le)
           (fun j _ => centered_row_moment (f j) ss hu (limit j) (nz j) (mean j) (var j))
         _ = _ := by simp only [prod_mul_distrib,←Real.exp_sum,prod_const,card_univ,←mul_sum,
               Fintype.card_fun,Nat.cast_pow]
  have b := (sum_le_sum lo).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ W)
    (fun w _ _ => prod_nonneg fun j _ => (exp_pos _).le)).trans hi)
  simp only [sum_const,nsmul_eq_mul] at b
  apply (mul_le_mul_iff_of_pos_right (exp_pos (s*δ))).mp
  apply b.trans_eq
  rw [show -s*δ+s^2*exp u*K*(∑ j,μ j)=s^2*exp u*K*(∑ j,μ j)-(s*δ) by ring,exp_sub]
  field_simp

#print axioms exp_le_centered_quadratic
#print axioms centered_row_moment
#print axioms centered_product_tail
end
end Erdos722.BlockRefinements
