import ThetaShortPrimeOrthogonality
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Fixed polynomials in character values and their conjugates, independent of the prime conductor. -/
namespace Arxiv.«2501.03234».ThetaConductorPolynomials
open Finset Complex DirichletCharacter ThetaCharacterPolynomialEnergy ThetaPrimitiveMomentLower
open ThetaShortPrimeOrthogonality
open scoped ComplexConjugate
noncomputable section

abbrev Index := ℕ+ × ℕ+
abbrev Poly := MonoidAlgebra ℂ Index
variable {p : ℕ} [Fact p.Prime]

def monomial (χ : DirichletCharacter ℂ p) : Index →* ℂ where
  toFun i := χ ((i.1:ℕ):ZMod p)*conj (χ ((i.2:ℕ):ZMod p))
  map_one' := by simp
  map_mul' i j := by simp [map_mul];ring

def eval (χ : DirichletCharacter ℂ p) : Poly →ₐ[ℂ] ℂ := MonoidAlgebra.lift ℂ ℂ Index (monomial χ)

def var (n : ℕ) : Poly := if h : 0<n then MonoidAlgebra.of ℂ Index (⟨n,h⟩,1) else 0
def bar (n : ℕ) : Poly := if h : 0<n then MonoidAlgebra.of ℂ Index (1,⟨n,h⟩) else 0

theorem var_eq (χ : DirichletCharacter ℂ p) (n : ℕ) : eval χ (var n)=χ (n:ZMod p) := by
  by_cases h : 0<n
  · simp [eval,var,h,monomial]
  · have hn : n=0 := by omega
    simp [hn,var,MulChar.map_nonunit _ (not_isUnit_zero (M₀:=ZMod p))]

theorem bar_eq (χ : DirichletCharacter ℂ p) (n : ℕ) : eval χ (bar n)=conj (χ (n:ZMod p)) := by
  by_cases h : 0<n
  · simp [eval,bar,h,monomial]
  · have hn : n=0 := by omega
    simp [hn,bar,MulChar.map_nonunit _ (not_isUnit_zero (M₀:=ZMod p))]

theorem expansion (χ : DirichletCharacter ℂ p) (P : Poly) :
    eval χ P=∑ i∈P.coeff.support,P.coeff i*monomial χ i := by
  rw [eval,MonoidAlgebra.lift_apply'];rfl

private def num (i j : Index) : ℕ := (i.1:ℕ)*(j.2:ℕ)

theorem correlation (i j : Index) (h : num i j+num j i<p) :
    2*(∑ χ∈good p,monomial χ i*conj (monomial χ j))=
      if num i j=num j i then (p.totient:ℂ) else 0 := by
  rw [←small (p:=p) (a:=num i j) (b:=num j i) (Nat.mul_pos i.1.pos j.2.pos) (Nat.mul_pos j.1.pos i.2.pos) h]
  congr 1
  unfold corr
  apply sum_congr rfl;intro χ _
  simp only [monomial,MonoidHom.coe_mk,OneHom.coe_mk,num,Nat.cast_mul,map_mul,conj_conj];ring

def amplitude (P : Poly) : ℂ := ∑ i∈P.coeff.support,∑ j∈P.coeff.support,
  if num i j=num j i then P.coeff i*conj (P.coeff j) else 0

theorem stable (P : Poly) : ∀ᶠ p : ℕ in Filter.atTop,∀ [Fact p.Prime],
    2*(∑ χ∈good p,‖eval χ P‖^2)=(p.totient:ℝ)*(amplitude P).re := by
  classical
  let s := P.coeff.support
  let B := ∑ i∈s,∑ j∈s,(num i j+num j i)
  filter_upwards [Filter.eventually_gt_atTop B] with p hp
  intro inst
  have hab (i) (hi : i∈s) (j) (hj : j∈s) : num i j+num j i<p :=
    lt_of_le_of_lt ((single_le_sum (f:=fun j => num i j+num j i) (fun _ _ => Nat.zero_le _) hj).trans (single_le_sum (f:=fun i => ∑ j∈s,(num i j+num j i)) (fun _ _ => Nat.zero_le _) hi)) hp
  have ex (χ : DirichletCharacter ℂ p) :
      eval χ P*conj (eval χ P)=∑ i∈s,∑ j∈s,(P.coeff i*conj (P.coeff j))*(monomial χ i*conj (monomial χ j)) := by
    rw [expansion]
    simp only [map_sum,map_mul,sum_mul,mul_sum,s]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _;ring
  have eq : 2*(∑ χ∈good p,eval χ P*conj (eval χ P))=(p.totient:ℂ)*amplitude P := by
    simp_rw [ex]
    rw [sum_comm]
    simp only [amplitude,mul_sum]
    apply sum_congr rfl;intro i hi
    rw [sum_comm]
    apply sum_congr rfl;intro j hj
    rw [←mul_sum,←mul_sum,mul_left_comm,correlation i j (hab i hi j hj)]
    split_ifs <;> ring
  simpa only [mul_re,re_ofNat,im_ofNat,zero_mul,sub_zero,re_sum,mul_conj,←Complex.sq_norm,
    ofReal_re,natCast_re,natCast_im] using congrArg Complex.re eq

#print axioms stable
end
end Arxiv.«2501.03234».ThetaConductorPolynomials
