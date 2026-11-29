import CunninghamJonesCubicGenerator
import CunninghamJonesCubicIndependentPoints

/-! A later dyadic cubic parameter forces rational rank at least two. -/
namespace CunninghamChain.JonesCubicCurve
open JonesShiftedFour
noncomputable section

/-- The independent point produced by an individual cubic coefficient. -/
theorem independent_parameter_point {u k : ℕ} (hu : 1<u) (hk : 1<k)
    (coeff : cubic u=jonesConstant (2*k+1)) :
    let x : ℚ := 3*u-1
    let y : ℚ := 3*2^(k+1)
    ∃ h : curve.Nonsingular x y, LinearIndependent ℤ (![P,.some x y h] : Fin 2 → curve.Point) := by
  let x : ℚ := 3*u-1
  let y : ℚ := 3*2^(k+1)
  have odd : Odd (2*k+1) := ⟨k,rfl⟩
  have dvd3 : 3∣2^(2*k+1)+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have scale : 3*cubic u = 2*(2^(2*k+1)+1) := by
    rw [coeff]
    unfold jonesConstant
    have := Nat.div_mul_cancel dvd3
    omega
  have sc : 3*(u:ℚ)*(u*(u-1)+1)=2*(2^(2*k+1)+1) := by
    simpa only [cubic,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (show 1≤u by omega),Nat.cast_one,
      Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using congrArg (Nat.cast : ℕ → ℚ) scale
  have ex : y^2=x^3+6*x-11 := by
    dsimp [x,y]
    rw [mul_pow,←pow_mul,show (k+1)*2=2*k+1+1 by omega,pow_succ 2 (2*k+1)]
    linear_combination -9*sc
  have h := on_curve ex
  refine ⟨h,independent_of_gate (Q:=.some x y h) ?_⟩
  have fac : k+1=(k-2)+3 := by omega
  refine ⟨3*(u:ℤ)-1,3*2^(k-2),1,by decide,by simp [x],?_⟩
  simp only [y,fac,pow_add,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_one,div_one]
  ring

#print axioms independent_parameter_point

theorem generator_rank_lower : 1 ≤ Module.rank ℤ curve.Point := by
  have independent : LinearIndependent ℤ (fun _ : Fin 1 => P) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a h i
    rw [Fin.sum_univ_one] at h
    fin_cases i
    change a 0=0
    by_contra nonzero
    have natZero : (a 0).natAbs • P=0 := by
      generalize hn : a 0=n at h ⊢
      cases n with
      | ofNat m => simpa using h
      | negSucc m =>
        change (-((m+1:ℕ):ℤ)) • P=0 at h
        rw [neg_zsmul,natCast_zsmul,neg_eq_zero] at h
        exact h
    exact generator_multiple_ne (Int.natAbs_pos.mpr nonzero) natZero
  simpa using independent.cardinal_le_rank

#print axioms generator_rank_lower

theorem rank_of_gate {Q : curve.Point} (hit : gate Q) : 2≤Module.rank ℤ curve.Point := by
  simpa using (independent_of_gate hit).cardinal_le_rank

theorem rank_of_later_parameter {t : ℕ} (h : cubicParameter t) (later : 3<t) :
    2≤Module.rank ℤ curve.Point := by
  obtain ⟨Q,hit⟩ := parameter_point h later
  exact rank_of_gate hit

theorem cubic_iff_three_of_rank (low : Module.rank ℤ curve.Point≤1) (t : ℕ) : cubicParameter t ↔ t=3 := by
  constructor
  · intro h
    by_contra ne
    have two := rank_of_later_parameter h (by have := h.1; omega)
    exact (by norm_num : ¬(2:Cardinal)≤1) (two.trans low)
  · rintro rfl
    exact ⟨by decide,by decide,2,by decide,by decide⟩

#print axioms rank_of_gate
#print axioms rank_of_later_parameter
#print axioms cubic_iff_three_of_rank
end
end CunninghamChain.JonesCubicCurve
