import HosoyaShiftedPrimeMesh
import HosoyaShiftedLargeIncidence

/-! Complementary divisors in the moving-offset range. -/
namespace Arxiv.«2211.10788».ShiftedPrimeTails
open Finset Real

def largeConstant (d : ℕ) := 131072*(2*(131072+d*131072)+9)

theorem mesh_large (x c r d : ℕ) (hc : c≤x) (hr : r≤x.sqrt) (ht : 2≤ mesh x) :
    (∑ p∈x.primesLE,((commonPrimes c r d p).filter (mesh x^12<·)).card) ≤
      largeConstant d*mesh x^12 := by
  let t := mesh x
  have t1 : 1≤t := by dsimp [t];omega
  have t4 : 1≤t^4 := one_le_pow₀ t1
  have t8 : 1≤t^8 := one_le_pow₀ t1
  have le48 : t^4≤t^8 := Nat.pow_le_pow_right t1 (by decide)
  have cover : x+c≤t^12*(131072*t^4) := calc
    _ ≤ 2*x := by omega
    _ ≤ 2*(65536*t^16) := Nat.mul_le_mul_left 2 (mesh_upper t1)
    _ = _ := by ring
  have sqrtBound : r≤131072*t^8 := by
    apply hr.trans
    have bound : x.sqrt^2 ≤ (131072*t^8)^2 := calc
      x.sqrt^2 ≤ x := Nat.sqrt_le' x
      _ ≤ 65536*t^16 := mesh_upper t1
      _ ≤ (131072*t^8)^2 := by
        rw [mul_pow,←pow_mul]
        exact Nat.mul_le_mul_right (t^16) (by decide)
    exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp bound
  have five : 5≤t^12 := by
    exact (by decide : 5≤2^12).trans (Nat.pow_le_pow_left ht 12)
  have lead := large_incidence c r d x (t^12) (131072*t^4) five cover
  apply lead.trans
  have m : d*(131072*t^4)≤d*(131072*t^8) := by gcongr
  have b : 9≤9*t^8 := by omega
  calc
    _ ≤ 131072*t^4*(2*(131072*t^8+d*(131072*t^8))+9*t^8) := by gcongr
    _ = largeConstant d*t^12 := by unfold largeConstant;ring

theorem mesh_budget {x : ℕ} (t1 : 1≤ mesh x) {j : ℕ} (hj : j≤15) :
    (mesh x:ℝ)^j ≤ ((x:ℝ)+1)/(mesh x:ℝ) := by
  have tp : (0:ℝ)< mesh x := by exact_mod_cast t1
  apply (le_div_iff₀ tp).mpr
  have low : (mesh x)^j*mesh x≤x := by
    rw [←pow_succ]
    exact (Nat.pow_le_pow_right t1 (by omega : j+1≤16)).trans (mesh_lower x)
  exact (by exact_mod_cast low : (mesh x:ℝ)^j*mesh x≤x).trans (by linarith)

#print axioms mesh_large
#print axioms mesh_budget
end Arxiv.«2211.10788».ShiftedPrimeTails
