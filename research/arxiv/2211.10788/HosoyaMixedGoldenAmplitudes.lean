import HosoyaGoldenTraceLattice
import LucasFibonacciToralGaps

/-! Binet coefficients for the two Hosoya diagonals and their shifted sites. -/
namespace Arxiv.«2211.10788».HosoyaMixedRank
open HosoyaRadicalClasses
noncomputable section

abbrev Site := HosoyaNeighbor × ℕ

theorem phi_sq_add : phi^2=phi+1 := by
  simp [phi,sq,QuadraticAlgebra.omega_mul_omega_eq_add,add_comm]

theorem star_phi_eq : star phi=1-phi := by
  ext <;> norm_num [phi,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

theorem star_phi_sq : (star phi)^2=star phi+1 := by
  simpa using congrArg star phi_sq_add

theorem root_distance : phi-star phi≠0 := by
  rw [star_phi_eq]
  intro z
  have h : (5:Golden)=0 := by linear_combination (2*phi-1)*z-4*phi_sq_add
  exact (by norm_num : (5:Golden)≠0) h

def amp (s : HosoyaNeighbor) : Golden :=
  ((s.value 1:Golden)-star phi*(s.value 0:Golden))/(phi-star phi)

theorem star_amp (s : HosoyaNeighbor) :
    star (amp s)=(phi*(s.value 0:Golden)-(s.value 1:Golden))/(phi-star phi) := by
  simp only [amp,star_div₀,star_sub,star_natCast,star_mul,star_star]
  rw [mul_comm (s.value 0:Golden) phi]
  rw [show star phi-phi= -(phi-star phi) by ring,div_neg]
  ring

theorem amp_pos (s : HosoyaNeighbor) : 0<realPlace (amp s) := by
  have one : 0 < (s.value 1:ℝ) := by exact_mod_cast (show 0<s.value 1 by cases s <;> decide)
  have zero : 0 ≤ (s.value 0:ℝ) := by positivity
  have gr := Real.one_lt_goldenRatio
  simp only [amp,map_div₀,map_sub,map_mul,map_natCast,star_phi_eq,map_one,real_phi]
  exact div_pos (sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by linarith) zero) one))
    (by linarith)

theorem binet (s : HosoyaNeighbor) (n : ℕ) :
    (s.value n:Golden)=amp s*phi^n+star (amp s)*(star phi)^n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [star_amp];simp only [pow_zero,mul_one,amp];field_simp [root_distance];ring
  | one => rw [star_amp];simp only [pow_one,amp];field_simp [root_distance];ring
  | more n h j =>
    rw [s.value_step,Nat.cast_add,h,j]
    have step (z : Golden) (hz : z^2=z+1) : z^(n+2)=z^(n+1)+z^n := by
      rw [pow_add,hz,pow_succ];ring
    rw [step phi phi_sq_add,step (star phi) star_phi_sq]
    ring

def siteAmp (e : ℕ) (i : Site) : Golden := amp i.1*phi^(i.2+e)

theorem binet_site (i : Site) (n e : ℕ) :
    (i.1.value (i.2+e+n):Golden)=siteAmp e i*phi^n+star (siteAmp e i)*(star phi)^n := by
  rw [binet]
  simp only [siteAmp,pow_add,star_mul,star_pow]
  ring

theorem site_pos (i : Site) (e : ℕ) : 0 < realPlace (siteAmp e i) := by
  simp only [siteAmp,map_mul,map_pow,real_phi]
  exact mul_pos (amp_pos _) (pow_pos Real.goldenRatio_pos _)

#print axioms binet_site
#print axioms site_pos
end
end Arxiv.«2211.10788».HosoyaMixedRank
