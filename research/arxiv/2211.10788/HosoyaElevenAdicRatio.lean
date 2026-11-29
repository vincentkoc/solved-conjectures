import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-! The valuation above 11 separates the two Hosoya torus ratios. -/
namespace Arxiv.«2211.10788».HosoyaRadicalClasses
open Polynomial
abbrev Golden := QuadraticAlgebra ℚ 1 1

instance golden_nonsquare : Fact (∀ r : ℚ, r^2 ≠ 1 + 1*r) := by
  constructor
  intro r hr
  have h : IsSquare (5:ℚ) := ⟨2*r-1,by nlinarith⟩
  have hi : IsSquare (5:ℤ) := (Rat.isSquare_intCast_iff (z:=5)).mp (by exact_mod_cast h)
  obtain ⟨z,hz⟩ := hi
  have za : -2 ≤ z ∧ z ≤ 2 := by constructor <;> nlinarith
  obtain ⟨zl,zu⟩ := za
  interval_cases z <;> norm_num at hz

noncomputable def phi : Golden := QuadraticAlgebra.omega
noncomputable def A : Golden := phi-2
noncomputable def B : Golden := (10+7*phi)/11

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem red_zero (x : ℤ_[11]) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [←RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton,PadicInt.norm_lt_one_iff_dvd]

private theorem padic_root : ∃ x : ℤ_[11], x*x=1+x ∧ PadicInt.toZMod x=4 := by
  let f : ℤ[X] := X^2-X-1
  have val : f.aeval (4:ℤ_[11])=11 := by norm_num [f]
  have deriv : f.derivative.aeval (4:ℤ_[11])=7 := by norm_num [f,derivative_sub,derivative_pow,map_ofNat]
  have small : ‖f.aeval (4:ℤ_[11])‖ < 1 := (red_zero _).mp (by rw [val,map_ofNat]; decide)
  have unit : ‖f.derivative.aeval (4:ℤ_[11])‖=1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    by_contra! h
    have z := (red_zero _).mpr h
    rw [deriv] at z
    rw [map_ofNat] at z
    exact (by decide : (7:ZMod 11) ≠ 0) z
  have ineq : ‖f.aeval (4:ℤ_[11])‖ < ‖f.derivative.aeval (4:ℤ_[11])‖^2 := by simpa [unit] using small
  obtain ⟨x,hx,near,_,_⟩ := hensels_lemma ineq
  refine ⟨x,?_,?_⟩
  · have : x^2-x-1=0 := by simpa [f] using hx
    linear_combination this
  · rw [unit] at near
    simpa only [map_sub,map_ofNat,sub_eq_zero] using (red_zero _).mpr near


private theorem unit_valuation {x : ℤ_[11]} (h : PadicInt.toZMod x ≠ 0) :
    (x:ℚ_[11]) ≠ 0 ∧ (x:ℚ_[11]).valuation = 0 := by
  have hx : x ≠ 0 := by intro hx; simp [hx] at h
  have nz := PadicInt.coe_ne_zero.mpr hx
  have norm : ‖(x:ℚ_[11])‖=1 := by
    change ‖x‖=1
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp (fun small => h ((red_zero _).mpr small)))
  have eq := (Padic.norm_eq_zpow_neg_valuation nz).symm.trans norm
  norm_num only [Nat.cast_ofNat] at eq
  have ex : -(x:ℚ_[11]).valuation=0 := (zpow_right_inj₀ (by norm_num : 0<(11:ℝ))
    (by norm_num : (11:ℝ)≠1)).mp (by simpa only [zpow_zero] using eq)
  exact ⟨nz,by omega⟩

/-- At the place above 11 where φ reduces to four, A is a unit and B has valuation −1. -/
theorem place_eleven : ∃ f : Golden →ₐ[ℚ] ℚ_[11],
    f A≠0 ∧ f B≠0 ∧ (f A).valuation=0 ∧ (f B).valuation= -1 := by
  obtain ⟨x,root,red⟩ := padic_root
  let f : Golden →ₐ[ℚ] ℚ_[11] := QuadraticAlgebra.lift
    ⟨(x:ℚ_[11]),by simpa using congrArg (fun z : ℤ_[11] => (z:ℚ_[11])) root⟩
  have phi_eq : f phi=(x:ℚ_[11]) := by
    change (0:ℚ) • (1:ℚ_[11]) + (1:ℚ) • (x:ℚ_[11]) = (x:ℚ_[11])
    simp
  obtain ⟨na,va⟩ := unit_valuation (x:=x-2) (by rw [map_sub,map_ofNat,red]; decide)
  obtain ⟨nc,vc⟩ := unit_valuation (x:=10+7*x) (by rw [map_add,map_mul,map_ofNat,map_ofNat,red]; decide)
  have aeq : f A = ((x-2:ℤ_[11]):ℚ_[11]) := by simp [A,phi_eq,map_ofNat]; norm_cast
  have beq : f B = ((10+7*x:ℤ_[11]):ℚ_[11])*(11:ℚ_[11])⁻¹ := by simp [B,phi_eq,map_ofNat,div_eq_mul_inv]; norm_cast
  refine ⟨f,?_⟩
  rw [aeq,beq]
  have np : (11:ℚ_[11])≠0 := by norm_num
  refine ⟨na,mul_ne_zero nc (inv_ne_zero np),va,?_⟩
  rw [Padic.valuation_mul nc (inv_ne_zero np),vc,Padic.valuation_inv]
  exact congrArg (fun z : ℤ => 0 + -z) (Padic.valuation_p (p:=11))

/-- Every power relation already forces the exponent of the target torus ratio to be a multiple of n. -/
theorem target_exponent_dvd {i j n : ℕ} {z : Golden} (h : z^n=A^i*B^j) : n ∣ j := by
  obtain ⟨f,na,nb,va,vb⟩ := place_eleven
  have eq := congrArg (fun w : Golden => (f w).valuation) h
  simp only [map_pow,map_mul,Padic.valuation_mul (pow_ne_zero _ na) (pow_ne_zero _ nb),
    Padic.valuation_pow,va,vb,mul_zero,zero_add,mul_neg_one] at eq
  exact_mod_cast (show (n:ℤ) ∣ j from ⟨-(f z).valuation,by rw [mul_neg,eq,neg_neg]⟩)

#print axioms place_eleven
#print axioms target_exponent_dvd
end Arxiv.«2211.10788».HosoyaRadicalClasses
