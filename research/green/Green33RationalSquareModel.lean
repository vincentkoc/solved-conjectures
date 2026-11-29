import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Tactic

/-! Polynomial part of a square root at infinity, over the rationals. -/
namespace Green33PolynomialRigidity
open Polynomial

private theorem cancel_equal_top {E V:ℚ[X]} {t:ℕ} (pos:0<t)
    (ed:E.natDegree=t) (vd:V.natDegree=t) (top:E.leadingCoeff=V.leadingCoeff) :
    (E-V).natDegree<t := by
  have bound:=(natDegree_sub_le E V).trans (show max E.natDegree V.natDegree≤t by omega)
  by_contra! h
  have eq:(E-V).natDegree=t:=by omega
  have nz:E-V≠0:=by intro zero;rw [zero,natDegree_zero] at eq;omega
  have one: (E-V).coeff t≠0:=by rw [←eq,coeff_natDegree];exact leadingCoeff_ne_zero.mpr nz
  have e:E.coeff t=E.leadingCoeff:=by rw [←ed,coeff_natDegree]
  have v:V.coeff t=V.leadingCoeff:=by rw [←vd,coeff_natDegree]
  rw [coeff_sub,e,v,top,sub_self] at one
  exact one rfl

private theorem improve (A B:ℚ[X]) (m:ℕ) (mp:0<m) (bm:B.Monic) (bd:B.natDegree=m)
    (a:ℚ) (an:a≠0) (E:ℚ[X]) (eq:E=A-C a*B^2) (range:m≤E.natDegree) (small:E.natDegree<2*m) :
    ∃ B':ℚ[X],B'.Monic ∧ B'.natDegree=m ∧ (A-C a*B'^2).natDegree<E.natDegree := by
  let t:=E.natDegree
  have ep:0<E.natDegree:=by omega
  let u:=E.leadingCoeff/(2*a)
  have un:u≠0:=div_ne_zero (leadingCoeff_ne_zero.mpr (by intro h;rw [h,natDegree_zero] at ep;omega))
    (mul_ne_zero (by norm_num) an)
  let D:ℚ[X]:=C u*X^(t-m)
  have dd:D.natDegree=t-m:=natDegree_C_mul_X_pow _ _ un
  have low:D.natDegree<B.natDegree:=by dsimp [t] at dd;omega
  let V:=C (2*a)*(B*D)
  have dn:D≠0:=by dsimp [D];exact mul_ne_zero (C_ne_zero.mpr un) (pow_ne_zero _ X_ne_zero)
  have vd:V.natDegree=t:=by
    dsimp [V];rw [natDegree_C_mul (mul_ne_zero (by norm_num) an),natDegree_mul bm.ne_zero dn,bd,dd]
    dsimp [t];omega
  have vt:V.leadingCoeff=E.leadingCoeff:=by
    dsimp [V,D];rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul,bm.leadingCoeff,one_mul,leadingCoeff_C_mul_X_pow]
    dsimp [u];field_simp
  have one:=cancel_equal_top ep rfl vd vt.symm
  have two:(C a*D^2).natDegree<t:=by
    rw [natDegree_C_mul an,natDegree_pow,dd];dsimp [t];omega
  refine ⟨B+D,bm.add_of_left (natDegree_lt_natDegree_iff dn |>.mp low),natDegree_add_eq_left_of_natDegree_lt low |>.trans bd,?_⟩
  rw [show A-C a*(B+D)^2=E-V-C a*D^2 by rw [eq];dsimp [V];rw [C_mul,C_ofNat];ring]
  exact (natDegree_sub_le ..).trans_lt (max_lt one two)

/-- Every positive even-degree polynomial has a monic rational square-root
model matching all coefficients down through half its degree. -/
theorem square_model (A:ℚ[X]) (m:ℕ) (mp:0<m) (deg:A.natDegree=2*m) :
    ∃ B:ℚ[X],B.Monic ∧ B.natDegree=m ∧ (A-C A.leadingCoeff*B^2).natDegree<m := by
  let a:=A.leadingCoeff
  have an:a≠0:=leadingCoeff_ne_zero.mpr (by intro e;rw [e,natDegree_zero] at deg;omega)
  have finish (t:ℕ) (small:t<2*m) (B:ℚ[X]) (mon:B.Monic) (bd:B.natDegree=m)
      (eq:(A-C a*B^2).natDegree=t) : ∃ B':ℚ[X],B'.Monic ∧ B'.natDegree=m ∧ (A-C a*B'^2).natDegree<m := by
    induction t using Nat.strong_induction_on generalizing B with
    | h t ih =>
      by_cases fit:t<m
      · exact ⟨B,mon,bd,eq.trans_lt fit⟩
      obtain ⟨B',mon',bd',next⟩:=improve A B m mp mon bd a an _ rfl (by omega) (by omega)
      exact ih _ (next.trans_eq eq) (by omega) B' mon' bd' rfl
  let B:ℚ[X]:=X^m
  let V:=C a*B^2
  have vd:V.natDegree=2*m:=by dsimp [V,B];rw [natDegree_C_mul an,natDegree_pow,natDegree_X_pow]
  have vt:V.leadingCoeff=A.leadingCoeff:=by simp [V,B,a]
  exact finish _ (cancel_equal_top (by omega) deg vd vt.symm) B (monic_X_pow _) (natDegree_X_pow _) rfl

#print axioms square_model
end Green33PolynomialRigidity
