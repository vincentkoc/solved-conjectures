import Green39BinomialTemplateEntropy

/-! # Finite logarithmic estimates for boundary codes and supersets of a core -/

open Real

namespace Green39TemplateCountBounds

theorem upper {p k D M : ℕ} (kp : 4≤k) (dk : 2*D≤k) (top : p<(k+1)^2)
    (card : M ≤ p*(2*((2*(D*k)+1)*p^(2*(D*k))))) :
    log (M:ℝ) ≤ (7+6*(D:ℝ))*k*log k := by
  have kr : 1≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have lg := Real.log_nonneg kr
  by_cases mp : M=0
  · simp only [mp,Nat.cast_zero,Real.log_zero];positivity
  have p3 : p≤k^3 := by nlinarith only [top,Nat.mul_le_mul_right (k^2) kp,Nat.mul_le_mul_right k kp,kp]
  have j3 : 2*(D*k)+1≤k^3 := by
    nlinarith only [Nat.mul_le_mul_right k dk,Nat.mul_le_mul_right (k^2) kp,kp]
  have a := Nat.mul_le_mul j3 (Nat.pow_le_pow_left p3 (2*(D*k)))
  have b := Nat.mul_le_mul (show 2≤k by omega) a
  have h := card.trans (Nat.mul_le_mul p3 b)
  have eq : k^3*(k*(k^3*(k^3)^(2*(D*k)))) = k^(7+3*(2*(D*k))) := by
    rw [pow_add,pow_mul];ring
  rw [eq] at h
  have l := Real.log_le_log (show 0<(M:ℝ) by exact_mod_cast Nat.pos_of_ne_zero mp)
    (by exact_mod_cast h : (M:ℝ) ≤ (k:ℝ)^(7+3*(2*(D*k))))
  rw [Real.log_pow] at l
  push_cast at l
  have mul := mul_le_mul_of_nonneg_right (show 1≤(k:ℝ) from kr) lg
  nlinarith only [l,mul]

theorem lower {p k h m : ℕ} (hm : h ≤ m) (big : k^2≤p) (half : 2*m≤k^2)
    (jpos : 0 < m-h) (kp : 0<k) {B : ℝ} (bp : 0<B) (cost : ((m-h:ℕ):ℝ) ≤ B*k) :
    ((m-h:ℕ):ℝ)*(log k-log (2*B)) ≤ log ((p-h).choose (m-h)) := by
  let j := m-h
  have fit : j≤p-h := by dsimp [j];omega
  have cut : h+j=m := by dsimp [j];omega
  have delta : (p-h)+1-j=p+1-m := by omega
  have sq : (k:ℝ)^2 ≤ 2*((p+1-m:ℕ):ℝ) := by
    exact_mod_cast (show k^2≤2*(p+1-m) by omega)
  have kpos : 0<(k:ℝ) := by exact_mod_cast kp
  have jp : 0<(j:ℝ) := by exact_mod_cast jpos
  have bpos : 0<2*B := by positivity
  have ratio : (k:ℝ)/(2*B) ≤ ((p+1-m:ℕ):ℝ)/j := by
    apply (div_le_div_iff₀ bpos jp).mpr
    change (j:ℝ)≤B*k at cost
    nlinarith only [mul_le_mul_of_nonneg_right cost kpos.le,mul_le_mul_of_nonneg_left sq bp.le]
  have l := log_le_log (div_pos kpos bpos) ratio
  rw [log_div kpos.ne' bpos.ne'] at l
  have choose := Green39BinomialTemplateEntropy.lower jpos fit
  rw [delta] at choose
  exact (mul_le_mul_of_nonneg_left l jp.le).trans choose

#print axioms upper
#print axioms lower

end Green39TemplateCountBounds
