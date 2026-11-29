import HosoyaSignedProjectiveZeros

/-! An integral obstruction for simultaneous affine-index zeros on the two diagonals. -/
namespace Arxiv.«2211.10788».HosoyaAffineAlgebra
open QuadraticAlgebra

def obstructionCoeff (k : ℤ) (e : ℕ) : FibAlg ℤ :=
  ((rootUnit ℤ)^k).val*(ω-4)^e

private theorem positive_power_im (n : ℕ) :
    ((ω:FibAlg ℤ)^n).im=Nat.fib n := by
  rw [upper_power]
  simp

private theorem nonzero_unit_power {k : ℤ} (hk : k≠0) :
    (((rootUnit ℤ)^k).val).im≠0 := by
  rcases k.eq_nat_or_neg with ⟨n,rfl | rfl⟩
  · simp only [zpow_natCast,Units.val_pow_eq_pow_val,rootUnit,positive_power_im]
    exact_mod_cast (Nat.fib_pos.mpr (by exact_mod_cast (show 0<(n:ℤ) by omega))).ne'
  · have hn : 0<n := by omega
    let u := rootUnit ℤ ^ n
    intro hz
    rw [zpow_neg,zpow_natCast] at hz
    change ((u⁻¹).val).im=0 at hz
    have e : u.val*(u⁻¹).val=1 := u.val_inv
    have real := congrArg QuadraticAlgebra.re e
    have imag := congrArg QuadraticAlgebra.im e
    change u.val.re*(u⁻¹).val.re+1*u.val.im*(u⁻¹).val.im=1 at real
    simp [hz] at real
    simp only [im_mul,hz,mul_zero,zero_add,add_zero] at imag
    have him : u.val.im≠0 := by
      change ((ω:FibAlg ℤ)^n).im≠0
      rw [positive_power_im]
      exact_mod_cast (Nat.fib_pos.mpr hn).ne'
    apply him
    have neq : (u⁻¹).val.re ≠ 0 := by intro zero;rw [zero,mul_zero] at real;omega
    exact (mul_eq_zero.mp imag).resolve_right neq

theorem obstruction_nonzero (k : ℤ) (e : ℕ) (nontrivial : e≠0 ∨ k≠0) :
    (obstructionCoeff k e).im≠0 := by
  rcases eq_or_ne e 0 with rfl | he
  · simpa [obstructionCoeff] using nonzero_unit_power (nontrivial.resolve_left (by simp))
  intro hz
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let x := modFibAlg 11 (obstructionCoeff k e)
  have hxi : x.im=0 := by change ((obstructionCoeff k e).im:ZMod 11)=0;simp [hz]
  let p := rootEval (4:ZMod 11) (by decide)
  let m := rootEval (-3:ZMod 11) (by decide)
  have same : p x=m x := by change x.re+4*x.im=x.re+(-3)*x.im;rw [hxi];ring
  have spec (h : FibAlg (ZMod 11) →+* ZMod 11) :
      h x=h (modFibAlg 11 ((rootUnit ℤ)^k).val)*(h ω-4)^e := by
    simp only [x,obstructionCoeff,map_mul,map_pow,map_sub,map_ofNat,modFibAlg_omega]
  have pval : p ω=4 := by simp [p,rootEval,scalarEval]
  have mval : m ω= -3 := by simp [m,rootEval,scalarEval]
  rw [spec,spec,pval,mval,sub_self,zero_pow he,mul_zero] at same
  have unit := (((rootUnit ℤ)^k).isUnit.map (modFibAlg 11)).map m
  exact (mul_ne_zero unit.ne_zero (pow_ne_zero _ (by decide : (-3:ZMod 11)-4≠0))) same.symm

#print axioms obstruction_nonzero
end Arxiv.«2211.10788».HosoyaAffineAlgebra
