import Green87TranscendentalPoissonBase
import Green87ExponentialResidueDegrees

/-! At a new prime power the old periods divide a common denominator
containing exactly one fewer factor of that prime. -/

namespace Green87PrimePowerProbabilitySeparation

open Finset Nat Polynomial Green87ExponentialResidueDegrees Green87TranscendentalPoissonBase

theorem witnesses {p : ℕ} (pp : p.Prime) (a : ℕ) :
    ∃ q : ℕ, 0 < q ∧ ¬p∣q ∧ lcmUpto (p^(a+1)-1)=p^a*q := by
  let L := lcmUpto (p^(a+1)-1)
  have high : 1 < p^(a+1) := one_lt_pow₀ pp.one_lt (by omega)
  have valpos : 0 < p^a := pow_pos pp.pos _
  have small : p^a ≤ p^(a+1)-1 := by
    have large := Nat.mul_le_mul_left (p^a) pp.two_le
    rw [pow_succ]; omega
  have hd : p^a ∣ L := dvd_lcm (s := Icc 1 (p^(a+1)-1)) (f := id)
    (mem_Icc.mpr ⟨valpos,small⟩)
  obtain ⟨q,eq⟩ := hd
  refine ⟨q,?_,?_,eq⟩
  · have pos : 0 < L := lcmUpto_pos _
    by_contra! zero; rw [Nat.eq_zero_of_le_zero zero,mul_zero] at eq; omega
  · intro div
    have full : p^(a+1)∣L := by rw [eq,pow_succ]; exact Nat.mul_dvd_mul_left _ div
    have enough := (pp.pow_dvd_iff_le_factorization (lcmUpto_ne_zero _)).mp full
    change a+1 ≤ (lcmUpto (p^(a+1)-1)).factorization p at enough
    rw [factorization_lcmUpto _ pp] at enough
    have below := (Nat.log_lt_iff_lt_pow pp.one_lt (by omega : p^(a+1)-1≠0)).mpr
      (by omega : p^(a+1)-1 < p^(a+1))
    omega

noncomputable def argument (L : ℕ) : ℝ := Real.exp (-(1/(L:ℝ)))

theorem argument_pow {b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    argument (b*c)^b=argument c := by
  rw [argument,←Real.exp_nat_mul,argument,Nat.cast_mul]
  congr 1
  field_simp

theorem separate {p : ℕ} (pp : p.Prime) (a : ℕ) {Q : ℚ[X]} (nz : Q≠0) (R : ℚ[X]) :
    argument (p^(a+1))*aeval (argument (lcmUpto (p^(a+1)-1))) Q ≠
      aeval (argument (lcmUpto (p^(a+1)-1))) R := by
  obtain ⟨q,hq,no,old⟩ := witnesses pp a
  let L := lcmUpto (p^(a+1)-1)
  let x := argument (p*L)
  have big := Nat.mul_pos pp.pos (lcmUpto_pos (p^(a+1)-1))
  have xp : x^p=argument L := argument_pow pp.pos (lcmUpto_pos _)
  have eq : p*L=q*p^(a+1) := by dsimp only [L]; rw [old,pow_succ]; ring
  have xq : x^q=argument (p^(a+1)) := by
    dsimp [x]; rw [eq]
    exact argument_pow hq (pow_pos pp.pos _)
  simpa only [xp,xq] using separation (x := x) (base big) pp.pos no nz R

end Green87PrimePowerProbabilitySeparation

#print axioms Green87PrimePowerProbabilitySeparation.witnesses
#print axioms Green87PrimePowerProbabilitySeparation.argument
#print axioms Green87PrimePowerProbabilitySeparation.argument_pow
#print axioms Green87PrimePowerProbabilitySeparation.separate
