import Green33MooreCharacterLaw
import Green33MooreHalfOrbit
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
/-! An order-four multiplier fixes the projected character values at a
chosen square root of minus one modulo a prime five modulo eight. -/
namespace Green33MooreOrbit
open Finset Polynomial
open scoped Polynomial Pointwise ComplexConjugate
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {p : ℕ} [Fact p.Prime]

noncomputable def traceAt (T : Finset G) (π : G→+ZMod p) (i : ZMod p) : ℂ :=
  ∑ a∈T,ZMod.stdAddChar (i*π a)

omit [Fintype G] [DecidableEq G] in
theorem trace_neg (T : Finset G) (symm : ∀ a∈T,-a∈T) (π : G→+ZMod p) (i : ZMod p) :
    traceAt T π (-i)=traceAt T π i := by
  apply sum_bij' (fun a _ => -a) (fun a _ => -a) symm symm (by simp) (by simp)
  intro a _
  simp [neg_mul,mul_neg]

omit [Fintype G] [DecidableEq G] in
theorem trace_real (T : Finset G) (symm : ∀ a∈T,-a∈T) (π : G→+ZMod p) (i : ZMod p) :
    ((traceAt T π i).re:ℂ)=traceAt T π i := by
  apply Complex.conj_eq_iff_re.mp
  rw [←trace_neg T symm π i]
  simp only [traceAt,map_sum,neg_mul,←AddChar.inv_apply_eq_conj,←AddChar.map_neg_eq_inv,neg_neg]
  simpa only [traceAt,neg_mul] using (trace_neg T symm π i).symm

theorem trace_double (T : Finset G) (zero : 0∈T) (symm : ∀ a∈T,-a∈T)
    (full : T+T=univ) (n : ℕ) (size : T.card=2*n+1)
    (ord : Fintype.card G=2*n^2+2*n+1) (π : G→+ZMod p) (onto : Function.Surjective π)
    {i : ZMod p} (nz : i≠0) : traceAt T π (2*i)=2*n-(traceAt T π i)^2 := by
  let χ := (ZMod.stdAddChar.mulShift i).compAddMonoidHom π
  have non : χ≠0 := by
    intro eq
    obtain ⟨a,ha⟩:=onto 1
    have ev:=DFunLike.congr_fun eq a
    change ZMod.stdAddChar (i*π a)=1 at ev
    rw [ha,mul_one,←(ZMod.stdAddChar (N:=p)).map_zero_eq_one] at ev
    exact nz (ZMod.injective_stdAddChar ev)
  have eq:=moore_character T zero symm full n size ord χ non
  have twice : (∑ a∈T,(χ+χ) a)=traceAt T π (2*i) := by
    apply sum_congr rfl
    intro a _
    change ZMod.stdAddChar (i*π a)*ZMod.stdAddChar (i*π a)=_
    rw [←AddChar.map_add_eq_mul];congr 1;ring
  rw [twice] at eq
  change (traceAt T π i)^2 + traceAt T π (2*i)=2*n at eq
  linear_combination eq

private theorem std_primitive : IsPrimitiveRoot (ZMod.stdAddChar (1:ZMod p)) p := by
  have ev (m:ℕ) : ZMod.stdAddChar (1:ZMod p)^m=ZMod.stdAddChar (m:ZMod p) := by
    rw [←AddChar.map_nsmul_eq_pow];simp [nsmul_eq_mul]
  constructor
  · rw [ev]; simp
  · intro m hm
    rw [ev,←(ZMod.stdAddChar (N:=p)).map_zero_eq_one] at hm
    exact (ZMod.natCast_eq_zero_iff m p).mp (ZMod.injective_stdAddChar hm)

/-- For each nonzero frequency, multiplication by the specified fourth
root preserves the complex character sum exactly. -/
theorem trace_quarter (T : Finset G) (zero : 0∈T) (symm : ∀ a∈T,-a∈T)
    (full : T+T=univ) (n : ℕ) (size : T.card=2*n+1)
    (ord : Fintype.card G=2*n^2+2*n+1) (π : G→+ZMod p) (onto : Function.Surjective π)
    (s : ℕ) (two : (2:ZMod p)≠0) (quart : (2:ZMod p)^(2*s) = -1)
    (root : (-(2*(T.card:ZMod p)))^s ≠ -1) {i : ZMod p} (inz : i≠0) :
    traceAt T π i=traceAt T π ((2:ZMod p)^s*i) := by
  let P (j:ZMod p) : ℤ[X] := ∑ a∈T, X^(j*π a).val
  let ζ:=ZMod.stdAddChar (1:ZMod p)
  have atζ (j:ZMod p) : aeval ζ (P j)=traceAt T π j := by
    simp only [P,map_sum,map_pow,aeval_X,traceAt,ζ]
    apply sum_congr rfl; intro a _
    rw [←AddChar.map_nsmul_eq_pow];simp [nsmul_eq_mul]
  have at1 (j:ZMod p) : (P j).eval 1=T.card := by simp [P,eval_finsetSum]
  let A j:=P ((2:ZMod p)^j*i)
  let B j:=P ((2:ZMod p)^j*((2:ZMod p)^s*i))
  have advance (v:ZMod p) (vn:v≠0) (j:ℕ) :
      aeval ζ (P ((2:ZMod p)^(j+1)*v)) = 2*n-(aeval ζ (P ((2:ZMod p)^j*v)))^2 := by
    rw [atζ,atζ,pow_succ',mul_assoc]
    exact trace_double T zero symm full n size ord π onto (mul_ne_zero (pow_ne_zero j two) vn)
  have first : aeval ζ (A s)=aeval ζ (B 0) := by simp [A,B]
  have second : aeval ζ (B s)=aeval ζ (A 0) := by
    simp only [B,A,atζ,pow_zero,one_mul,←mul_assoc,←pow_add,←two_mul,quart,neg_one_mul]
    exact trace_neg T symm π i
  have eq:=half_orbit_equal (std_primitive (p:=p)) A B T.card s (2*n)
    (fun _=>at1 _) (fun _=>at1 _) (advance _ inz)
    (advance _ (mul_ne_zero (pow_ne_zero s two) inz)) first second root
  change aeval ζ (P ((2:ZMod p)^0*i))=aeval ζ (P ((2:ZMod p)^0*((2:ZMod p)^s*i))) at eq
  simpa only [atζ,pow_zero,one_mul] using eq

#print axioms trace_quarter
end Green33MooreOrbit
