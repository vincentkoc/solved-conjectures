import HosoyaElevenAdicRatio
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Primitivity of the golden ratio in the positive real embedding. -/
namespace Arxiv.«2211.10788».HosoyaRadicalClasses
open Polynomial

noncomputable def realPlace : Golden →ₐ[ℚ] ℝ := QuadraticAlgebra.lift
  ⟨Real.goldenRatio,by simp [←sq,add_comm]⟩

theorem real_phi : realPlace phi = Real.goldenRatio := by
  change (0:ℚ) • (1:ℝ) + (1:ℚ) • Real.goldenRatio = Real.goldenRatio
  simp

private theorem phi_sq : phi^2=phi+1 := by
  simp [phi,sq,QuadraticAlgebra.omega_mul_omega_eq_add,add_comm]

private theorem integral_trace {z : Golden} (hz : IsIntegral ℤ z) :
    ∃ t : ℤ, (t:ℚ)=QuadraticAlgebra.trace z := by
  have s : IsIntegral ℤ (star z) := IsIntegral.map (starRingEnd Golden).toIntAlgHom hz
  have ht := hz.add s
  rw [←QuadraticAlgebra.algebraMap_trace_eq_add_star] at ht
  exact IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algebraMap_iff (algebraMap ℚ Golden).injective).mp ht)

/-- The golden ratio has no proper power root in its real quadratic field. -/
theorem phi_primitive {z : Golden} {k : ℕ} (hk : 1<k) (h : z^k=phi) : False := by
  have np : QuadraticAlgebra.norm phi = -1 := by norm_num [QuadraticAlgebra.norm_def,phi]
  have nz : (QuadraticAlgebra.norm z)^k= -1 := by simpa only [map_pow,np] using congrArg QuadraticAlgebra.norm h
  have odd : Odd k := by
    rcases Nat.even_or_odd k with he|ho
    · have nn := he.pow_nonneg (QuadraticAlgebra.norm z)
      rw [nz] at nn
      norm_num at nn
    exact ho
  have norm : QuadraticAlgebra.norm z = -1 := odd.pow_inj.mp (nz.trans odd.neg_one_pow.symm)
  have eq : (realPlace z)^k = Real.goldenRatio := by simpa only [map_pow,real_phi] using congrArg realPlace h
  have lo : 1 < realPlace z := odd.strictMono_pow.lt_iff_lt.mp (by rw [one_pow,eq]; exact Real.one_lt_goldenRatio)
  have hi : realPlace z < Real.goldenRatio := by
    by_contra! ge
    have cmp := (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (show 2≤k by omega)).trans
      (pow_le_pow_left₀ Real.goldenRatio_pos.le ge k)
    rw [eq,Real.goldenRatio_sq] at cmp
    linarith
  have zi : IsIntegral ℤ z := by
    apply IsIntegral.of_pow (by omega : 0<k)
    rw [h]
    refine ⟨X^2-X-1,?_,?_⟩
    · monicity!
    · simp [phi_sq]
  obtain ⟨t,ht⟩ := integral_trace zi
  have poly := QuadraticAlgebra.sq_sub_trace_smul_add_norm_eq_zero z
  rw [Algebra.smul_def,←ht,norm] at poly
  have eqn := congrArg realPlace poly
  simp only [map_add,map_sub,map_pow,map_mul,AlgHom.commutes,map_neg,map_one,map_zero] at eqn
  have tri : (realPlace z)^2 - (t:ℝ)*realPlace z -1=0 := by norm_num [sub_eq_add_neg] at eqn ⊢; exact eqn
  have tp : 0 < (t:ℝ) := by
    by_contra! neg
    nlinarith only [tri,mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1) lo,
      mul_nonpos_of_nonpos_of_nonneg neg (by linarith : 0 ≤ realPlace z)]
  have t1 : (1:ℝ) ≤ t := by
    have : (0:ℤ)<t := by exact_mod_cast tp
    exact_mod_cast (show (1:ℤ)≤t by omega)
  nlinarith only [tri,Real.goldenRatio_sq,
    mul_pos (sub_pos.mpr hi) (show 0 < Real.goldenRatio+realPlace z-1 by linarith [Real.goldenRatio_pos]),
    mul_le_mul_of_nonneg_right t1 (by linarith : 0 ≤ realPlace z)]

#print axioms phi_primitive

private theorem root_of_coprime_powers {G : Type*} [CommGroup G] {x y : G} {u v : ℕ}
    (cop : u.Coprime v) (eq : x^u=y^v) : ∃ z : G, z^u=y := by
  obtain ⟨a,b,h⟩ := cop.isCoprime
  refine ⟨y^a*x^b,?_⟩
  rw [←zpow_natCast, mul_zpow,←zpow_mul,←zpow_mul, mul_comm b (u:ℤ),
    zpow_mul x, zpow_natCast,eq,←zpow_natCast y v,←zpow_mul,←zpow_add]
  exact (congrArg (fun e : ℤ => y^e) (by simpa [mul_comm] using h)).trans (zpow_one _)

private theorem phi_ne : phi ≠ 0 := by
  intro h
  have eq := real_phi
  rw [h,map_zero] at eq
  exact Real.goldenRatio_ne_zero eq.symm

/-- Positivity lets one cancel the gcd of the two exponents inside the real embedding. -/
theorem phi_exponent_dvd {z : Golden} {n m : ℕ} (hn : 0<n)
    (hz : 0 ≤ realPlace z) (eq : z^n=phi^m) : n ∣ m := by
  let g := n.gcd m
  let u := n/g
  let v := m/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have un : u*g=n := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have vm : v*g=m := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have cop : u.Coprime v := Nat.coprime_div_gcd_div_gcd gp
  have pos : 0<u := Nat.div_pos (Nat.gcd_le_left _ hn) gp
  have red : z^u=phi^v := by
    apply realPlace.injective
    rw [map_pow,map_pow]
    change realPlace z ^ u = realPlace phi ^ v
    rw [real_phi]
    apply (pow_left_inj₀ (pow_nonneg hz _) (pow_nonneg Real.goldenRatio_pos.le _) gp.ne').mp
    rw [←pow_mul,←pow_mul,un,vm,←real_phi]
    simpa only [map_pow] using congrArg realPlace eq
  have zn : z≠0 := by
    intro h
    rw [h,zero_pow hn.ne'] at eq
    exact (pow_ne_zero m phi_ne) eq.symm
  have ur : (Units.mk0 z zn)^u = (Units.mk0 phi phi_ne)^v := Units.ext (by simpa using red)
  obtain ⟨w,hw⟩ := root_of_coprime_powers cop ur
  have u1 : u=1 := by
    by_contra h
    apply phi_primitive (show 1<u by omega) (z:=(w:Golden))
    simpa using congrArg (fun a : Goldenˣ => (a:Golden)) hw
  rw [u1,one_mul] at un
  exact un ▸ Nat.gcd_dvd_right n m

#print axioms phi_exponent_dvd
end Arxiv.«2211.10788».HosoyaRadicalClasses
