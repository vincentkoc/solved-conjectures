import Green33DilatedPeakTradeoff

/-! Allow the gap at the maximum to decrease with the doubling
fiber size. A separate estimate applies when the maximum is large. -/
namespace Green33TernaryDeficit
open Finset
open scoped Classical

theorem variable_peak_tradeoff {I:Type} [Fintype I] [Nonempty I] (a:I→ℝ) (k d t:ℝ)
    (kp:0<k) (dp:1≤d) (tp:1≤t) (large:256*t^2*d≤k) (nn:∀ i,0≤a i)
    (mass:(∑ i,a i)≤5*k*d) (energy:k^2-8*t*(k*d)≤∑ i,a i^2)
    (pairs:∀ i j,i≠j → a i*a j≤50*t*(k*d)) (cap:∀ i,16*t*a i≤(16*t-1)*k) :
    k≤10000*t*d^3 ∨ k≤16000*t^2*d^2 := by
  obtain ⟨u,_,top⟩:=exists_max_image (univ:Finset I) a univ_nonempty
  let M:=a u
  let R:=(∑ i,a i^2)-M^2
  have m0:0≤M:=nn u
  have t0:0≤t:=by linarith
  have d0:0≤d:=by linarith
  have mk:M≤k:=by
    apply le_of_mul_le_mul_left (a:=16*t) _ (by positivity)
    linarith only [cap u,kp]
  have emax:(∑ i,a i^2)≤M*(5*k*d):=calc
    _≤∑ i,M*a i:=sum_le_sum (fun i _=>by rw [sq];exact mul_le_mul_of_nonneg_right (top i (mem_univ _)) (nn i))
    _≤_:=by rw [←mul_sum];exact mul_le_mul_of_nonneg_left mass m0
  have margin:256*t^2*(k*d)≤k^2:=by nlinarith only [mul_le_mul_of_nonneg_right large kp.le]
  have mid:256*t*(k*d)≤k^2:=(by
    have b:t≤t^2:=by nlinarith only [mul_nonneg t0 (sub_nonneg.mpr tp)]
    gcongr : 256*t*(k*d)≤256*t^2*(k*d)).trans margin
  have rest:M*R≤250*t*k^2*d^2:=calc
    _=∑ i∈univ.erase u,M*(a i)^2:=by
      have eq:=sum_erase_add univ (fun i=>a i^2) (mem_univ u)
      dsimp only [M,R];rw [←mul_sum,←eq];ring
    _≤∑ i∈univ.erase u,(50*t*(k*d))*a i:=by
      apply sum_le_sum;intro i hi
      have b:=mul_le_mul_of_nonneg_right (pairs u i (ne_of_mem_erase hi).symm) (nn i)
      dsimp only [M];nlinarith only [b]
    _≤(50*t*(k*d))*(5*k*d):=by
      rw [←mul_sum];apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg (erase_subset u univ) (fun i _ _=>nn i)).trans mass
    _=_:=by ring
  by_cases small:2*M≤k
  · left
    have gap:k^2≤4*R:=by
      have b:=mul_self_le_mul_self (mul_nonneg (by norm_num) m0) small
      dsimp only [R];nlinarith only [b,energy,mid,sq_nonneg k]
    have mcap:M≤1000*t*d^2:=by
      apply le_of_mul_le_mul_right (a:=k^2) _ (sq_pos_of_pos kp)
      nlinarith only [rest,mul_le_mul_of_nonneg_left gap m0]
    apply le_of_mul_le_mul_right (a:=k) _ kp
    nlinarith only [energy,mid,emax,mul_le_mul_of_nonneg_right mcap (show 0≤5*k*d by positivity)]
  · right
    have deficit:k^2≤32*t*R:=by
      have left:=mul_le_mul_of_nonneg_right (cap u) kp.le
      have right:=mul_le_mul_of_nonneg_right mk m0
      have reduction:=mul_le_mul_of_nonneg_left right (show 0≤16*t by positivity)
      have e:=mul_le_mul_of_nonneg_left energy (show 0≤32*t by positivity)
      dsimp only [R,M] at *
      nlinarith only [left,reduction,e,margin]
    apply le_of_mul_le_mul_right (a:=k^2) _ (sq_pos_of_pos kp)
    have lb:=mul_le_mul_of_nonneg_right (le_of_not_ge small) (sq_nonneg k)
    nlinarith only [lb,mul_le_mul_of_nonneg_left deficit m0,
      mul_le_mul_of_nonneg_left rest (show 0≤64*t by positivity)]

#print axioms variable_peak_tradeoff
end Green33TernaryDeficit
