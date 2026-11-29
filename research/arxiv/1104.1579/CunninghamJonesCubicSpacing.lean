import CunninghamJonesCubicResidue

/-! Spacing between any two prescribed cubic coefficients, with no residue-class restriction. -/
namespace CunninghamChain.JonesShiftedFour

private theorem coordinate_mod_three {t x : ℕ} (h : x^3+6*x=9*2^(t+1)+11) : x%3=2 := by
  have eq := congrArg (fun n : ℕ => (n:ZMod 3)) h
  push_cast at eq
  have cube : (x:ZMod 3)^3=(x:ZMod 3) := ZMod.pow_card _
  rw [cube] at eq
  have six : (6:ZMod 3)=0 := by decide
  have nine : (9:ZMod 3)=0 := by decide
  rw [six,nine,zero_mul,zero_mul,add_zero,zero_add] at eq
  have sm : x ≡ 11 [MOD 3] := (ZMod.natCast_eq_natCast_iff ..).mp eq
  exact sm

/-- Distinct cubic parameters are separated by a factor of three even across residue classes. -/
theorem cubic_parameter_triple_gap {t u : ℕ} (ht : cubicParameter t) (hu : cubicParameter u)
    (lt : t<u) : 3*t+4≤u := by
  obtain ⟨x,hx,ex⟩ := cubic_parameter_equation ht
  obtain ⟨y,_,ey⟩ := cubic_parameter_equation hu
  let A := 2^(t+1)
  have more : 2^(t+1)<2^(u+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have inc : x<y := by
    by_contra! le
    have := Nat.pow_le_pow_left le 3
    omega
  have odd : Odd x := by
    rcases Nat.even_or_odd x with h|h
    · have ev := (h.pow_of_ne_zero (by decide : 3≠0)).add (h.mul_left 6)
      rw [ex,pow_succ] at ev
      obtain ⟨z,hz⟩ := ev
      omega
    · exact h
  have r1 : x^3+6*x ≡ 11 [MOD A] := by
    rw [ex]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left A 9)).add_right 11
  have r2 : y^3+6*y ≡ 11 [MOD A] := by
    rw [ey]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow 2 (show t+1≤u+1 by omega)) 9)).add_right 11
  have da : A∣y-x := (Nat.modEq_iff_dvd' inc.le).mp (cubic_residue odd (r1.trans r2.symm))
  have d3 : 3∣y-x := (Nat.modEq_iff_dvd' inc.le).mp ((coordinate_mod_three ex).trans (coordinate_mod_three ey).symm)
  have co : Nat.Coprime 3 A := (show Nat.Coprime 3 2 by decide).pow_right _
  have step := Nat.le_of_dvd (show 0<y-x by omega) (co.mul_dvd_of_dvd_of_dvd d3 da)
  have cube : (3*A)^3≤y^3 := Nat.pow_le_pow_left (by omega) 3
  have pw : A^3=2^(3*t+3) := by
    unfold A
    rw [←pow_mul]
    congr 1
    omega
  rw [mul_pow,pw] at cube
  by_contra! lo
  have ub := Nat.pow_le_pow_right (by decide : 0<2) (show u+1≤(3*t+3)+1 by omega)
  rw [pow_succ] at ub
  have : 2≤2^(3*t+3) := (Nat.one_lt_pow (by omega) (by decide : 1<2))
  omega

#print axioms cubic_parameter_triple_gap
end CunninghamChain.JonesShiftedFour
