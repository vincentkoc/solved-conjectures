import LehmerTotientDivisorFibers
import LehmerTotientReciprocalTail

/-! # A square-root bound uniform in the number of prime factors -/

open Finset Real
namespace LehmerTotient.WitnessCounts

theorem cutoff_count {X K Y : ℕ} (yp : 0 < Y) :
    ((witnesses X K).card:ℝ) ≤ (2*K+1)*(Y:ℝ)+4*exp 1*X/Y := by
  let T := Icc Y (2*K*Y)
  have first := finite_count (X:=X) (K:=K) yp
  have realFirst : ((witnesses X K).card:ℝ) ≤ Y+
      ∑ d ∈ T, (((X/(d*d.totient):ℕ):ℝ)+1) := by
    exact_mod_cast first
  have divBound : ∑ d ∈ T, (((X/(d*d.totient):ℕ):ℝ)+1) ≤
      ∑ d ∈ T, ((X:ℝ)*(1/((d:ℝ)*d.totient))+1) := by
    apply sum_le_sum
    intro d _
    have step := Nat.cast_div_le (α:=ℝ) (m:=X) (n:=d*d.totient)
    rw [Nat.cast_mul] at step
    rw [mul_one_div]
    exact add_le_add step le_rfl
  have size : (T.card:ℝ) ≤ (2*K:ℝ)*Y := by
    have sz : T ⊆ Ioc 0 (2*K*Y) := by
      intro d h
      obtain ⟨lo,hi⟩ := mem_Icc.mp h
      exact mem_Ioc.mpr ⟨yp.trans_le lo,hi⟩
    have cmp := card_le_card sz
    rw [Nat.card_Ioc,Nat.sub_zero] at cmp
    exact_mod_cast cmp
  have mass := mul_le_mul_of_nonneg_left (reciprocal_tail (Z:=2*K*Y) yp) (Nat.cast_nonneg X)
  have combined := realFirst.trans (add_le_add (le_refl (Y:ℝ)) divBound)
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one] at combined
  change (X:ℝ)*(∑ d ∈ T,1/((d:ℝ)*d.totient)) ≤ _ at mass
  have normalize : (X:ℝ)*(4*exp 1/Y) = 4*exp 1*X/Y := by ring
  rw [normalize] at mass
  linarith only [combined,size,mass]

theorem uniform_count {X K : ℕ} (kp : 0 < K) (kx : K ≤ X) :
    ((witnesses X K).card:ℝ) ≤ (6+4*exp 1)*sqrt ((K:ℝ)*X) := by
  have kr : 0 < (K:ℝ) := by exact_mod_cast kp
  have xr : (K:ℝ) ≤ X := by exact_mod_cast kx
  let t := sqrt ((X:ℝ)/K)
  have one : 1 ≤ t := by
    apply Real.le_sqrt_of_sq_le
    simpa only [one_pow] using (one_le_div kr).mpr xr
  have tp : 0 < t := lt_of_lt_of_le zero_lt_one one
  let Y := ⌈t⌉₊
  have yp : 0 < Y := Nat.ceil_pos.mpr tp
  have low : t ≤ (Y:ℝ) := Nat.le_ceil _
  have high : (Y:ℝ) ≤ 2*t := by
    have := Nat.ceil_lt_add_one tp.le
    change (Y:ℝ) < t+1 at this
    linarith
  have tsq : t^2=(X:ℝ)/K := Real.sq_sqrt (by positivity)
  have eq : (K:ℝ)*t^2=X := by rw [tsq];field_simp
  have scale : sqrt ((K:ℝ)*X)=K*t := by
    have sn := Real.sqrt_nonneg ((K:ℝ)*X)
    have rhs : 0 ≤ (K:ℝ)*t := by positivity
    nlinarith only [congrArg ((K:ℝ)*·) eq,Real.sq_sqrt (show 0 ≤ (K:ℝ)*X by positivity),sn,rhs]
  have cost := cutoff_count (K:=K) (X:=X) yp
  rw [scale]
  have ky := mul_le_mul_of_nonneg_left high kr.le
  have ky2 : (Y:ℝ) ≤ (K:ℝ)*Y := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ K by exact_mod_cast kp) (Nat.cast_nonneg Y)
  have tail : (4*exp 1*X)/Y ≤ (4*exp 1)*((K:ℝ)*t) := by
    apply (div_le_iff₀ (by exact_mod_cast yp : (0:ℝ)<Y)).mpr
    have comp := mul_le_mul_of_nonneg_left low (show 0 ≤ 4*exp 1*((K:ℝ)*t) by positivity)
    nlinarith only [comp,congrArg ((4*exp 1)*·) eq]
  linarith only [cost,ky,ky2,tail]

end LehmerTotient.WitnessCounts

#print axioms LehmerTotient.WitnessCounts.cutoff_count
#print axioms LehmerTotient.WitnessCounts.uniform_count
