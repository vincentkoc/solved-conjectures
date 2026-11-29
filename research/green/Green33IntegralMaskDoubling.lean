import Green33MaskConvolution
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.NumberTheory.Cyclotomic.Basic

/-! A rational-valued Fourier mask at odd order has doubling-invariant signs. -/
namespace Green33PolynomialRigidity
open Finset Polynomial Green33CoreSpectrum
open scoped Classical
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem double_root {N:ℕ} (np:0<N) (odd:Odd N) {ζ:ℂ} (root:IsPrimitiveRoot ζ N)
    (P:ℤ[X]) (y:ℤ) (value:aeval ζ P=(y:ℂ)) : aeval (ζ^2) P=(y:ℂ) := by
  let Q:=P-C y
  have van:aeval ζ Q=0:=by simp [Q,value]
  obtain ⟨R,div⟩:=minpoly.isIntegrallyClosed_dvd (root.isIntegral np) van
  rw [←cyclotomic_eq_minpoly root np] at div
  have prim:=root.pow_of_coprime 2 (Nat.coprime_two_left.mpr odd)
  have van2:aeval (ζ^2) Q=0:=by
    rw [div,aeval_mul,cyclotomic_eq_minpoly prim np,minpoly.aeval,zero_mul]
  simpa [Q,sub_eq_zero] using van2

omit [DecidableEq G] in
/-- Fourier inversion writes Nσ(χ) as an integer polynomial at a primitive
N-th root. Evaluating at its square fixes that integer and doubles χ. -/
theorem doubling_sign (S:Finset (Freq G)) (odd:Odd (Fintype.card G)) (half:∀ z:G,∃ u,u+u=z)
    (y:G→ℤ) (integer:∀ x,mask (pattern S) x=(y x:ℂ)) (j:Freq G) :
    pattern S (twice half j)=pattern S j := by
  let N:=Fintype.card G
  have np:0<N:=Fintype.card_pos
  let : NeZero N:=⟨np.ne'⟩
  let ζ:ℂ:=Complex.exp (2*Real.pi*Complex.I/N)
  have root:IsPrimitiveRoot ζ N:=Complex.isPrimitiveRoot_exp N np.ne'
  have each (x:G):∃ i:ℕ,ζ^i=j.val x:=by
    have order:(j.val x)^N=1:=by rw [←j.val.map_nsmul_eq_pow,show N • x=0 from card_nsmul_eq_zero,j.val.map_zero_eq_one]
    obtain ⟨i,_,e⟩:=root.eq_pow_of_pow_eq_one order;exact ⟨i,e⟩
  choose i rep using each
  let P:ℤ[X]:=∑ x:G,C (y x)*X^(i x)
  let z:ℤ:=if j∈S then N else -(N:ℤ)
  have sig:(z:ℂ)=(N:ℂ)*(pattern S j:ℂ):=by dsimp [z,pattern];split_ifs <;> simp
  have first:aeval ζ P=(z:ℂ):=by
    rw [sig,←mask_transform]
    simp only [P,map_sum,aeval_mul,aeval_C,aeval_X_pow]
    apply sum_congr rfl;intro x _;rw [rep,integer];simp [mul_comm]
  have second:aeval (ζ^2) P=(N:ℂ)*(pattern S (twice half j):ℂ):=by
    rw [←mask_transform]
    simp only [P,map_sum,aeval_mul,aeval_C,aeval_X_pow]
    apply sum_congr rfl;intro x _
    change _=(j.val x*j.val x)*mask (pattern S) x
    rw [integer,←pow_mul,Nat.mul_comm 2, pow_mul,rep];simp [pow_two,mul_comm]
  have both: (N:ℂ)*(pattern S (twice half j):ℂ)=(N:ℂ)*(pattern S j:ℂ):=
    second.symm.trans ((double_root np odd root P z first).trans sig)
  exact_mod_cast mul_left_cancel₀ (show (N:ℂ)≠0 by exact_mod_cast np.ne') both

#print axioms doubling_sign
end Green33PolynomialRigidity
