import Green33DilatedHistogramLaw

/-! A quantitative concentration estimate for nonnegative histograms.
High total energy, limited mass and pair products force a dominant site. -/
namespace Green33DilatedProfile
open Finset
open scoped Classical

theorem peak_tradeoff {I:Type} [Fintype I] [Nonempty I] (a:I→ℝ) (k d:ℝ)
    (positive:0<k) (dpos:1≤d) (large:128*d≤k) (nonneg:∀ z,0≤a z)
    (mass:(∑ z,a z)≤5*(k*d)) (energy:k^2-8*(k*d)≤∑ z,a z^2)
    (pairs:∀ x y,x≠y → a x*a y≤50*(k*d)) (cap:∀ z,4*a z≤3*k) :
    k≤10000*d^3 := by
  obtain ⟨u,_,maximal⟩:=exists_max_image (univ:Finset I) a univ_nonempty
  have top (z:I):a z≤a u:=maximal z (mem_univ _)
  let M:=a u
  have m0:0≤M:=nonneg u
  have w0:0≤k*d:=mul_nonneg positive.le (by linarith)
  have emax:(∑ z,a z^2)≤M*(5*(k*d)):=calc
    _≤∑ z,M*a z:=sum_le_sum (fun z _=>by rw [sq];exact mul_le_mul_of_nonneg_right (top z) (nonneg z))
    _≤_:=by rw [←mul_sum];exact mul_le_mul_of_nonneg_left mass m0
  have center:4*M≤3*k:=cap u
  have centerSq:(4*M)^2≤(3*k)^2:=
    pow_le_pow_left₀ (by positivity) center 2
  have margin:128*(k*d)≤k^2:=by nlinarith only [mul_le_mul_of_nonneg_left large positive.le]
  have residual:k^2/4≤(∑ z,a z^2)-M^2:=by nlinarith only [energy,centerSq,margin]
  have diag: M*((∑ z,a z^2)-M^2)=∑ z∈univ.erase u,M*(a z)^2 := by
    have eq:=sum_erase_add (s:=univ) (fun z=>a z^2) (mem_univ u)
    dsimp only [M];rw [←mul_sum,←eq];ring
  have rest:M*((∑ z,a z^2)-M^2)≤50*(k*d)*(5*(k*d)):=calc
    _=∑ z∈univ.erase u,M*(a z)^2 := diag
    _≤∑ z∈univ.erase u,(50*(k*d))*a z:=by
      apply sum_le_sum;intro z hz
      have h:=mul_le_mul_of_nonneg_right (pairs u z (ne_of_mem_erase hz).symm) (nonneg z)
      dsimp only [M];nlinarith only [h]
    _≤_:=by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg (erase_subset u univ) (fun z _ _=>nonneg z)).trans mass
  have mcap:M≤1000*d^2:=by
    apply le_of_mul_le_mul_right (a:=k^2) _ (sq_pos_of_pos positive)
    nlinarith only [rest,mul_le_mul_of_nonneg_left residual m0]
  have lower:k^2/2≤M*(5*(k*d)):=by linarith only [energy,emax,margin,sq_nonneg k]
  apply le_of_mul_le_mul_right (a:=k) _ positive
  nlinarith only [lower,mul_le_mul_of_nonneg_right mcap (show 0≤5*(k*d) by positivity)]

#print axioms peak_tradeoff
end Green33DilatedProfile
