import LychrelFixedWidthCount

/-! An exponential exception estimate in the physical decimal length. -/
namespace LychrelNumbers.NineRuns
open Real

theorem packed_exception {T B r d : ℕ} (hT : 0<T) (hd : d=2*(B*(2*T+3))+r) :
    ((earlyStarts T d).card : ℝ) / 10^d ≤ exp (-(B:ℝ)/10^(2*T+6)) := by
  let L := 2*T+3
  have cnt := window_count hT (B:=B) (r:=r) hd
  have mulbase : (100:ℕ)^L=10^(2*T)*10^(2*T+6) := by
    rw [← Nat.pow_add,show (100:ℕ)=10^2 by decide,← pow_mul]
    congr 1
    dsimp [L]; omega
  have le : (10:ℕ)^(2*T) ≤ 100^L := by
    rw [mulbase]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have pow_id : (10:ℝ)^d=((100:ℝ)^L)^B*10^r := by
    rw [show d=2*L*B+r by rw [hd]; dsimp [L]; ring,pow_add,pow_mul,pow_mul]
    norm_num
  have cnt' : ((earlyStarts T d).card : ℝ) ≤
      ((100:ℝ)^L-10^(2*T))^B*10^r := by
    have hh := Nat.cast_le (α:=ℝ).mpr cnt
    change _ ≤ (((100^L-10^(2*T))^B*10^r : ℕ):ℝ) at hh
    push_cast [Nat.cast_sub le] at hh
    exact hh
  have ratio : ((100:ℝ)^L-10^(2*T))/100^L=1-1/10^(2*T+6) := by
    have h : (100:ℝ)^L=10^(2*T)*10^(2*T+6) := by exact_mod_cast mulbase
    rw [h]
    field_simp
  have pos : 0 ≤ 1-1/(10:ℝ)^(2*T+6) := by
    rw [← ratio]; exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast le)) (by positivity)
  calc
    _ ≤ (((100:ℝ)^L-10^(2*T))^B*10^r)/10^d := by gcongr
    _ = (1-1/(10:ℝ)^(2*T+6))^B := by
      rw [← ratio,div_pow,pow_id]; field_simp
    _ ≤ (exp (-(1/(10:ℝ)^(2*T+6))))^B := by
      apply pow_le_pow_left₀ pos
      linarith [add_one_le_exp (-(1/(10:ℝ)^(2*T+6)))]
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem finite_exception {T : ℕ} (hp : 0<T) (d : ℕ) :
    ((earlyStarts T d).card : ℝ)/10^d ≤
      exp (-((d/(4*T+6):ℕ):ℝ)/10^(2*T+6)) := by
  apply packed_exception (B:=d/(4*T+6)) (r:=d%(4*T+6)) hp
  have h := Nat.div_add_mod d (4*T+6)
  calc
    d = (4*T+6)*(d/(4*T+6)) + d%(4*T+6) := h.symm
    _ = _ := by ring

#print axioms LychrelNumbers.NineRuns.finite_exception
end LychrelNumbers.NineRuns
