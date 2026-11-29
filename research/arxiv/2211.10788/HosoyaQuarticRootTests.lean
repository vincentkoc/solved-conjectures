import HosoyaCubicSplittingFields
import Erdos478SimultaneousModularWitness

/-! Integer root tests for the quadratic, cubic and quartic Hosoya exclusions. -/
namespace Arxiv.«2211.10788».QuarticTests
open Polynomial CubicFields Erdos478 Erdos478.FrobeniusCounts
noncomputable section

inductive Test
  | sourceCubic | targetCubic | imaginary | five | eleven | sourceQuartic | targetQuartic
  deriving DecidableEq

instance : Fintype Test := Fintype.ofList
  [.sourceCubic,.targetCubic,.imaginary,.five,.eleven,.sourceQuartic,.targetQuartic]
  (by intro i; cases i <;> simp)

def quadratic {R : Type*} [CommRing R] (d : R) : R[X] := X^2 - C d
def biquadratic {R : Type*} [CommRing R] (a b : R) : R[X] := X^4 + C a*X^2 + C b

def form (R : Type*) [CommRing R] : Test → R[X]
  | .sourceCubic => CubicFields.sourceCubic R
  | .targetCubic => scaledTarget R
  | .imaginary => quadratic (-1)
  | .five => quadratic 5
  | .eleven => quadratic 11
  | .sourceQuartic => biquadratic (-4) 5
  | .targetQuartic => biquadratic (-484) (-6655)

theorem form_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : Test) :
    (form R i).map f = form S i := by
  cases i <;> simp [form,quadratic,biquadratic,CubicFields.sourceCubic,scaledTarget,Polynomial.map_ofNat,_root_.map_ofNat]

theorem form_monic (R : Type*) [CommRing R] [Nontrivial R] (i : Test) : (form R i).Monic := by
  cases i <;> simp only [form,quadratic,biquadratic,CubicFields.sourceCubic,scaledTarget] <;> monicity!

def size : Test → ℕ
  | .sourceCubic | .targetCubic => 3
  | .imaginary | .five | .eleven => 2
  | .sourceQuartic | .targetQuartic => 4

theorem form_degree (R : Type*) [CommRing R] [Nontrivial R] (i : Test) :
    (form R i).natDegree = size i := by
  cases i <;> simp only [form,size,quadratic,biquadratic,CubicFields.sourceCubic,scaledTarget] <;>
    compute_degree!

private lemma separable_certificate {K : Type*} [Field K] {f A B : K[X]} {d : K}
    (hd : d ≠ 0) (cert : A*f+B*f.derivative=C d) : f.Separable := by
  refine ⟨C d⁻¹*A,C d⁻¹*B,?_⟩
  calc
    _ = C d⁻¹ * (A*f+B*f.derivative) := by ring
    _ = 1 := by rw [cert,←map_mul,inv_mul_cancel₀ hd,map_one]

private lemma simple_cubic {K : Type*} [Field K] (a b : K) (hd : 4*a^3+27*b^2 ≠ 0) :
    (X^3 + C a*X + C b).Separable := by
  apply separable_certificate (A:=27*C b-18*C a*X) (B:=(6*C a*X-9*C b)*X+4*(C a)^2) hd
  simp [Polynomial.derivative_mul,Polynomial.C_ofNat]
  ring

private lemma simple_biquadratic {K : Type*} [Field K] (a b : K)
    (hd : 4*b*(a^2-4*b) ≠ 0) : (biquadratic a b).Separable := by
  apply separable_certificate (A:=4*((C a)^2-4*C b+2*C a*X^2))
    (B:= -(X*(2*(C a)^2-4*C b+2*C a*X^2))) hd
  simp [biquadratic,Polynomial.derivative_mul,Polynomial.C_ofNat]
  ring

/-- Nonvanishing conditions for separability, valid over each witness prime field. -/
def regular (K : Type*) [Field K] : Test → Prop
  | .sourceCubic => 4*(-3:K)^3+27*3^2 ≠ 0
  | .targetCubic => 4*(-363:K)^3+27*(-3267)^2 ≠ 0
  | .imaginary => (2:K) ≠ 0 ∧ (-1:K) ≠ 0
  | .five => (2:K) ≠ 0 ∧ (5:K) ≠ 0
  | .eleven => (2:K) ≠ 0 ∧ (11:K) ≠ 0
  | .sourceQuartic => 4*(5:K)*((-4)^2-4*5) ≠ 0
  | .targetQuartic => 4*(-6655:K)*((-484)^2-4*(-6655)) ≠ 0

theorem form_separable (K : Type*) [Field K] (i : Test) (h : regular K i) :
    (form K i).Separable := by
  cases i with
  | sourceCubic =>
    have eq : form K .sourceCubic = X^3+C (-3:K)*X+C (3:K) := by
      simp [form,CubicFields.sourceCubic,Polynomial.C_ofNat]; ring
    rw [eq]; exact simple_cubic _ _ h
  | targetCubic =>
    have eq : form K .targetCubic = X^3+C (-363:K)*X+C (-3267:K) := by
      simp [form,scaledTarget,Polynomial.C_ofNat]; ring
    rw [eq]; exact simple_cubic _ _ h
  | imaginary => exact separable_X_pow_sub_C (n:=2) _ h.1 h.2
  | five => exact separable_X_pow_sub_C (n:=2) _ h.1 h.2
  | eleven => exact separable_X_pow_sub_C (n:=2) _ h.1 h.2
  | sourceQuartic => exact simple_biquadratic _ _ h
  | targetQuartic => exact simple_biquadratic _ _ h

/-- A single number field supplies all seven root actions. -/
def productPoly : ℚ[X] := ∏ i : Test, form ℚ i
abbrev FieldOfTests := productPoly.SplittingField

theorem form_splits (i : Test) : (form FieldOfTests i).Splits := by
  let f := algebraMap ℚ FieldOfTests
  have mon : productPoly.Monic := monic_prod_of_monic _ _ (fun j _ => form_monic ℚ j)
  rw [← form_map f i]
  exact (SplittingField.splits productPoly).of_dvd (mon.map f).ne_zero
    (Polynomial.map_dvd f (Finset.dvd_prod_of_mem (form ℚ) (Finset.mem_univ i)))

#print axioms form_separable
#print axioms form_splits
end
end Arxiv.«2211.10788».QuarticTests
