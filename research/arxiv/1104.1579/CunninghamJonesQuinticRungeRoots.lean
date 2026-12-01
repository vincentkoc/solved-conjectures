import CunninghamJonesQuinticTraceCriterion

/-! A strengthened Perron bound for the integral sextic used in the Runge calculation. -/
namespace CunninghamChain.QuinticRunge
open Polynomial
noncomputable section

def six {K : Type*} [CommRing K] (c₅ c₄ c₃ c₂ c₁ c₀ : K) : K[X] :=
  X^6+C c₅*X^5+C c₄*X^4+C c₃*X^3+C c₂*X^2+C c₁*X+C c₀

theorem six_monic {K : Type*} [CommRing K] [Nontrivial K] (a b c d e f : K) :
    (six a b c d e f).Monic := by unfold six;monicity!

theorem six_degree {K : Type*} [CommRing K] [Nontrivial K] (a b c d e f : K) :
    (six a b c d e f).natDegree=6 := by unfold six;compute_degree!

private theorem tail_norm (a b c d e z : ℂ) (big : 1≤‖z‖) :
    ‖a*z^4+b*z^3+c*z^2+d*z+e‖ ≤ (‖a‖+‖b‖+‖c‖+‖d‖+‖e‖)*‖z‖^4 := by
  have tri : ‖a*z^4+b*z^3+c*z^2+d*z+e‖ ≤ ‖a*z^4‖+‖b*z^3‖+‖c*z^2‖+‖d*z‖+‖e‖ := by
    calc _ ≤ ‖a*z^4+b*z^3+c*z^2+d*z‖+‖e‖ := norm_add_le _ _
         _ ≤ _ := by
           have t₁ := norm_add_le (a*z^4) (b*z^3)
           have t₂ := norm_add_le (a*z^4+b*z^3) (c*z^2)
           have t₃ := norm_add_le (a*z^4+b*z^3+c*z^2) (d*z)
           linarith only [t₁,t₂,t₃]
  rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,norm_pow] at tri
  apply tri.trans
  simp only [add_mul]
  gcongr
  all_goals first | decide | exact pow_le_pow_right₀ big (by decide) | exact le_self_pow₀ big (by decide) |
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ big)

theorem sextic_irreducible {a b c d e f : ℤ} (nz : f≠0)
    (height : 2*(|b|+|c|+|d|+|e|+|f|) < |a|) (size : 6 < |a|) :
    Irreducible ((six a b c d e f).map (Int.castRingHom ℚ)) := by
  let P := six a b c d e f
  have fm : P.Monic := six_monic ..
  have deg : P.natDegree=6 := six_degree ..
  let pc := P.map (Int.castRingHom ℂ)
  have mapP : pc=six (a:ℂ) b c d e f := by simp [pc,P,six]
  have sum : pc.roots.sum=-(a:ℂ) := by
    have h := (IsAlgClosed.splits pc).nextCoeff_eq_neg_sum_roots_of_monic (fm.map _)
    have n : pc.nextCoeff=(a:ℂ) := by
      rw [mapP,nextCoeff_of_natDegree_pos (by rw [six_degree]; decide),six_degree]
      simp only [six,coeff_add,coeff_C_mul,coeff_X_pow,coeff_mul_X,coeff_C]
      norm_num
    rw [n] at h
    linear_combination h
  refine irreducible_of_dominant_trace (f:=P) fm (by rw [deg];decide) (by simpa [P,six,mul_coeff_zero] using nz) (-(a:ℂ)) sum ?_ ?_
  · rw [deg,norm_neg,Complex.norm_intCast,←Int.cast_abs]
    exact_mod_cast size
  intro z hz big
  have root := isRoot_of_mem_roots hz
  change pc.eval z=0 at root
  rw [mapP] at root
  simp only [six,eval_add,eval_mul,eval_pow,eval_X,eval_C] at root
  have eq : (z-(-(a:ℂ)))*z^5= -((b:ℂ)*z^4+c*z^3+d*z^2+e*z+f) := by linear_combination root
  let S := ‖(b:ℂ)‖+‖(c:ℂ)‖+‖(d:ℂ)‖+‖(e:ℂ)‖+‖(f:ℂ)‖
  have mass : 2*S<‖(-(a:ℂ))‖ := by
    simp only [S,norm_neg,Complex.norm_intCast,←Int.cast_abs]
    exact_mod_cast height
  have bound := tail_norm b c d e f z big
  rw [←norm_neg (b*z^4+c*z^3+d*z^2+e*z+f),←eq,norm_mul,norm_pow,pow_succ ‖z‖ 4] at bound
  have prod : ‖z-(-(a:ℂ))‖*‖z‖≤S := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0<‖z‖^4)).mp
    change ‖z-(-(a:ℂ))‖*(‖z‖^4*‖z‖) ≤ S*‖z‖^4 at bound
    simpa only [mul_assoc,mul_left_comm,mul_comm] using bound
  have zn : ‖z-(-(a:ℂ))‖≤S := (le_mul_of_one_le_right (norm_nonneg _) big).trans prod
  have sz : S<‖z‖ := by
    have tr := norm_sub_norm_le (-(a:ℂ)) z
    rw [norm_sub_rev] at tr
    linarith
  exact le_of_not_gt fun gt => (not_lt_of_ge prod) (sz.trans (lt_mul_of_one_lt_left (by linarith) gt))

#print axioms sextic_irreducible
end
end CunninghamChain.QuinticRunge
