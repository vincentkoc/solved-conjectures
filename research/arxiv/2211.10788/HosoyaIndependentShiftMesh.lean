import HosoyaIndependentShiftIncidence
import HosoyaShiftedMeshBudget

/-! Large common primes leave a complementary divisor of order at most the fourth mesh power. -/
namespace Arxiv.«2211.10788».SignedPrimeTails
open Finset ShiftedPrimeTails

def largeCoefficient (c : ℤ) (b d : ℕ) := 131072*(2*((b-(d:ℤ)*c).natAbs+d*131072)+6)

theorem mesh_large (c : ℤ) (b d x : ℕ) (hc : c.natAbs ≤ x) (ht : 2 ≤ mesh x) :
    (∑ p∈x.primesLE,((primeDivisors c b d p).filter (mesh x^12<·)).card)  ≤
      largeCoefficient c b d*mesh x^8 := by
  let t := mesh x
  have t1 : 1 ≤ t := by dsimp [t];omega
  have t4 : 1 ≤ t^4 := one_le_pow₀ t1
  have cover : x+c.natAbs ≤ t^12*(131072*t^4) := calc
    _  ≤  2*x := by omega
    _  ≤  2*(65536*t^16) := Nat.mul_le_mul_left 2 (mesh_upper t1)
    _ = _ := by ring
  have five : 5 ≤ t^12 := (by decide : 5 ≤ 2^12).trans (Nat.pow_le_pow_left ht 12)
  apply (SignedPrimeTails.large_incidence c b d x (t^12) (131072*t^4) five cover).trans
  let s := (b-(d:ℤ)*c).natAbs
  have off : s ≤ s*t^4 := Nat.le_mul_of_pos_right _ t4
  have six : 6 ≤ 6*t^4 := by omega
  change 131072*t^4*(2*(s+d*(131072*t^4))+6) ≤ 131072*(2*(s+d*131072)+6)*t^8
  calc
    _  ≤  131072*t^4*(2*(s*t^4+d*(131072*t^4))+6*t^4) := by gcongr
    _ = _ := by ring

#print axioms mesh_large
end Arxiv.«2211.10788».SignedPrimeTails
