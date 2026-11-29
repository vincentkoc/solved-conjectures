import Mathlib.Tactic

/-! An integral centered vector with the sign-mask second moment cannot
occupy a mixed square root in a composite modulus. -/
namespace Green33PolynomialRigidity
open Finset
open scoped Classical

/-- For N centered integer samples of mean square N−1, a single residue
class modulo N must be +1 or −1. -/
theorem common_residue {G:Type*} [Fintype G] (y:G→ℤ)
    (large:1<Fintype.card G) (mean:∑ x:G,y x=0)
    (second:∑ x:G,(y x)^2=(Fintype.card G:ℤ)*(Fintype.card G-1))
    (t:ℤ) (tn:0≤t) (tb:t<Fintype.card G) (same:∀ x,(Fintype.card G:ℤ)∣y x-t) :
    t=1 ∨ t=Fintype.card G-1 := by
  let N:ℤ:=Fintype.card G
  have np:1<N:=by dsimp [N];exact_mod_cast large
  change ∑ x:G,(y x)^2=N*(N-1) at second
  change t<N at tb
  change ∀ x,N∣y x-t at same
  have each (x:G):0≤(y x-t)*(y x-t+N):=by
    obtain ⟨z,hz⟩:=same x
    rw [hz];by_cases zp:0≤z
    · exact mul_nonneg (mul_nonneg (by omega) zp) (by positivity)
    · have zn:N*z+N≤0:=by nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0≤N by omega) (show z+1≤0 by omega)]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) zn
  have bound:0≤N*(N-1+(t^2-N*t)):=by
    have non:=sum_nonneg (s:=(univ:Finset G)) (fun x _=>each x)
    simp_rw [show ∀ x,(y x-t)*(y x-t+N)=(y x)^2+(N-2*t)*y x+(t^2-N*t) by intro x;ring,
      sum_add_distrib,←mul_sum,mean,mul_zero,add_zero,second,sum_const,card_univ,nsmul_eq_mul] at non
    change 0≤N*(N-1)+N*(t^2-N*t) at non
    linarith only [non]
  have narrow:0≤N-1+(t^2-N*t):=nonneg_of_mul_nonneg_right bound (by omega)
  have notzero:t≠0:=by
    intro z;subst t
    choose v hv using same
    have id:N^2*(∑ x:G,(v x)^2)=N*(N-1):=by
      rw [←second,mul_sum];apply sum_congr rfl
      intro x _;have h:=hv x;rw [sub_zero] at h;rw [h,mul_pow]
    have ds:N∣N-1:=by
      refine ⟨∑ x:G,(v x)^2,?_⟩
      apply mul_left_cancel₀ (show N≠0 by omega)
      nlinarith only [id]
    have one:N∣1:=by simpa using dvd_sub (dvd_refl N) ds
    have le:=Int.le_of_dvd (by decide : (0:ℤ)<1) one
    omega
  change t=1 ∨ t=N-1
  by_contra! no
  have product:=mul_pos (show 0<t-1 by omega) (show 0<N-t-1 by omega)
  nlinarith only [narrow,product]

#print axioms common_residue
end Green33PolynomialRigidity
