import Green32DilateParameterScales

/-! # Uniform error bounds for window size and pair overlap -/

namespace Green32GapScaleErrors

open Green32DilateParameterScales

theorem exponents {p k J L : ℕ} (jp : 0<J) (big : 20*J^4≤k)
    (sq : k^2≤p) (width : L≤4*k*J) :
    (L:ℝ)*k/((p-L-k:ℕ):ℝ) - (L:ℝ)*k/p ≤ 40/(J:ℝ)^2 ∧
    (height L k J:ℝ)*k/p ≤ 162/(J:ℝ)^2 := by
  have jr : 0<(J:ℝ) := Nat.cast_pos.mpr jp
  have jk : J^4≤k := by omega
  have kpos : 0<k := by have := Nat.one_le_pow 4 _ jp; omega
  have kr : 0<(k:ℝ) := Nat.cast_pos.mpr kpos
  have hs : (k:ℝ)^2 ≤ p := by exact_mod_cast sq
  have pp : 0<(p:ℝ) := (sq_pos_of_pos kr).trans_le hs
  have wid : (L:ℝ) ≤ 4*k*J := by exact_mod_cast width
  have jone : 1≤(J:ℝ) := by exact_mod_cast jp
  have jpow : (J:ℝ)^4 ≤ k := by exact_mod_cast jk
  have rr := Green32DilateParameterScales.room jp big sq width
  have split : ((p-L-k:ℕ):ℝ) = (p:ℝ)-L-k := by rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  have double : 2*((L:ℝ)+k) ≤ p := by exact_mod_cast rr.le
  have den : 0<(p:ℝ)-L-k := by linarith only [pp,double]
  have alpha : (L:ℝ)*k/p ≤ 4*J := by
    apply (div_le_iff₀ pp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right wid kr.le,mul_le_mul_of_nonneg_right hs jr.le]
  have beta : ((L:ℝ)+k)/((p:ℝ)-L-k) ≤ 10*J/k := by
    apply (div_le_div_iff₀ den kr).mpr
    have top : (L:ℝ)+k ≤ 5*k*J := by nlinarith only [wid,mul_le_mul_of_nonneg_left jone kr.le]
    have bottom : (k:ℝ)^2 ≤ 2*((p:ℝ)-L-k) := by linarith only [double,hs]
    nlinarith only [mul_le_mul_of_nonneg_right top kr.le,mul_le_mul_of_nonneg_right bottom jr.le]
  constructor
  · rw [split]
    calc
      _ = ((L:ℝ)*k/p)*(((L:ℝ)+k)/((p:ℝ)-L-k)) := by field_simp; ring
      _ ≤ (4*J)*(10*J/k) := mul_le_mul alpha beta (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ kr (sq_pos_of_pos jr)).mpr
        nlinarith only [jpow]
  · have h : (height L k J:ℝ)*J^2 ≤ 162*k := by exact_mod_cast overlaps jp jk width
    apply (div_le_div_iff₀ pp (sq_pos_of_pos jr)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h kr.le,hs]

theorem menu_cost {p k J L M : ℕ} (jp : 0<J) (big : 20*J^4≤k) (sq : k^2≤p)
    (lp : 0<L) (width : L≤4*k*J) (mp : 0<M) :
    (((2*J^4+1)^2+1:ℕ):ℝ)/((M:ℝ)*(p/L:ℕ)) ≤ 80*(J:ℝ)^9/((k:ℝ)*M) := by
  have h : (k:ℝ) ≤ ((p/L:ℕ):ℝ)*(8*J) := by exact_mod_cast tiles jp big sq lp width
  have c : (((2*J^4+1)^2+1:ℕ):ℝ) ≤ 10*(J:ℝ)^8 := by exact_mod_cast catalogue jp
  have mp' : 0<(M:ℝ) := Nat.cast_pos.mpr mp
  have kp : 0<k := by have := Nat.one_le_pow 4 _ jp; omega
  have bn : 0<p/L := Nat.div_pos (by have := room jp big sq width; omega) lp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have e := mul_le_mul c h (Nat.cast_nonneg _) (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right e mp'.le]

end Green32GapScaleErrors

#print axioms Green32GapScaleErrors.exponents
#print axioms Green32GapScaleErrors.menu_cost
