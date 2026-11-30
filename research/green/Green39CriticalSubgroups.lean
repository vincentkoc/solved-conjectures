import Mathlib

/-! # Choosing a cyclic ambient order at every critical sample size -/

open Real

namespace Green39CriticalSubgroups

noncomputable def blocks (k M : ℕ) : ℕ := ⌈(k:ℝ)^2/M⌉₊
noncomputable def width (k M : ℕ) : ℕ := ⌈(k:ℝ)^2/(blocks k M:ℝ)⌉₊

theorem geometry {k M : ℕ} (kp : 0<k) (room : k≤M) :
    let b := blocks k M
    let m := width k M
    0<b ∧ b≤k ∧ 0 < m ∧ m≤M ∧ k^2≤b*m ∧ (b*m).sqrt=k := by
  let b := blocks k M
  let m := width k M
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  have mr : 0<(M:ℝ) := by exact_mod_cast kp.trans_le room
  have bp : 0<b := Nat.ceil_pos.mpr (div_pos (sq_pos_of_pos kr) mr)
  have br : 0<(b:ℝ) := by exact_mod_cast bp
  have fit : b≤k := Nat.ceil_le.mpr ((div_le_iff₀ mr).mpr (by
    have h : (k:ℝ)≤M := by exact_mod_cast room
    nlinarith only [mul_le_mul_of_nonneg_left h kr.le]))
  have ceil_b : (k:ℝ)^2/M≤b := Nat.le_ceil _
  have fit' : m≤M := Nat.ceil_le.mpr ((div_le_iff₀ br).mpr (by
    have h := (div_le_iff₀ mr).mp ceil_b;linarith only [h,mul_comm (M:ℝ) (b:ℝ)]))
  have mp : 0 < m := Nat.ceil_pos.mpr (div_pos (sq_pos_of_pos kr) br)
  have ceil_m : (k:ℝ)^2/b ≤ m := Nat.le_ceil _
  have at_least := (div_le_iff₀ br).mp ceil_m
  have below : (m:ℝ)<(k:ℝ)^2/b+1 := Nat.ceil_lt_add_one (div_nonneg (sq_nonneg _) br.le)
  have above := mul_lt_mul_of_pos_right below br
  rw [add_mul,div_mul_cancel₀ _ br.ne',one_mul] at above
  have fitr : (b:ℝ)≤k := by exact_mod_cast fit
  have order : k^2≤b*m := by exact_mod_cast (show (k:ℝ)^2 ≤ b*(m:ℝ) by linarith only [at_least,mul_comm (b:ℝ) (m:ℝ)])
  refine ⟨bp,fit,mp,fit',order,(Nat.eq_sqrt'.mpr ⟨order,?_⟩).symm⟩
  exact_mod_cast (show (b:ℝ)*m<((k:ℝ)+1)^2 by nlinarith only [above,fitr,kr])

theorem ceiling_error {k M : ℕ} (kp : 0<k) (mp : 0 < M) :
    let b := blocks k M
    let a := (M:ℝ)/k
    0≤a-k/b ∧ a-k/b≤a^2/k := by
  let b := blocks k M
  let a := (M:ℝ)/k
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  have mr : 0<(M:ℝ) := by exact_mod_cast mp
  have bp : 0<b := Nat.ceil_pos.mpr (div_pos (sq_pos_of_pos kr) mr)
  have br : 0<(b:ℝ) := by exact_mod_cast bp
  have ar : 0<a := div_pos mr kr
  have eq : (k:ℝ)/a=(k:ℝ)^2/M := by dsimp [a];field_simp
  have lo : (k:ℝ)/a ≤ b := by rw [eq];exact Nat.le_ceil _
  have hi : (b:ℝ)<(k:ℝ)/a+1 := by rw [eq];exact Nat.ceil_lt_add_one (by positivity)
  have first := (div_le_iff₀ ar).mp lo
  have second := mul_lt_mul_of_pos_right hi ar
  rw [add_mul,div_mul_cancel₀ _ ar.ne',one_mul] at second
  have delta : a-(k:ℝ)/b=(b*a-k)/b := by field_simp
  have last : a/b≤a^2/k := (div_le_div_iff₀ br kr).mpr (by nlinarith only [mul_le_mul_of_nonneg_left first ar.le])
  change 0≤a-(k:ℝ)/b ∧ a-k/b≤a^2/k
  rw [delta]
  exact ⟨div_nonneg (by linarith only [first]) br.le,(div_le_div_of_nonneg_right (by linarith only [second]) br.le).trans last⟩

#print axioms geometry
#print axioms ceiling_error

end Green39CriticalSubgroups
