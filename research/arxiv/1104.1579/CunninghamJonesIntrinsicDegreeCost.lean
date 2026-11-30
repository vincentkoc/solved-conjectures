import CunninghamJonesCompositeOrderPacking
import CunninghamJonesWholeDegreeCost
import CunninghamJonesLargeFactorBudget
import CunninghamJonesTypicalOrderExceptions
import CunninghamJonesOrderScale

/-! A common intrinsic layer-cost bound for typical odd degrees. -/
namespace CunninghamChain.JonesFactorCounting
open Nat Finset
open scoped Classical
noncomputable section

def degreeLossExponent (j : ℕ) := 18000000*(degreeOrderScale (Nat.log 2 j))^7

def nearSquareDegree (j : ℕ) : Prop :=
  Odd j ∧ (14*(layerCost j+2))^2≤2^(degreeLossExponent j)*j

def oddOrderCertificate (j : ℕ) : Prop :=
  ∃ B r : ℕ, j≤2^B*orderOf (2:ZMod j)^2 ∧
    j.divisors.card≤2^r ∧ B+2*r+13≤degreeLossExponent j

theorem certificate_outside_order_exceptions {X j : ℕ} (odd : Odd j) (jx : j≤X)
    (nl : 2≤Nat.log 2 X) (uLarge : 2≤degreeOrderScale (Nat.log 2 X)) (high : Nat.log 2 X/2≤Nat.log 2 j)
    (u : ℕ) (eq : u=degreeOrderScale (Nat.log 2 X))
    (small : smallPrimePart (2^(u^6)) j≤2^(u^7))
    (outside : j∉orderExceptions X u) : oddOrderCertificate j := by
  have up : 0<u := eq ▸ order_scale_pos _
  have ran := mem_Icc.mpr ⟨odd.pos,jx⟩
  have a : j∉squareMultipleCover (2^(u^6)) X := fun h => outside (mem_union_left _ (mem_union_left _ h))
  have b : j∉shiftedMultipleCover (2^u) X := fun h => outside (mem_union_left _ (mem_union_right _ h))
  have c : j∉lowOrderCover X u := fun h => outside (mem_union_right _ (mem_union_left _ h))
  have d : j.divisors.card≤2^u := by
    by_contra! bad
    exact outside (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ran,bad.le⟩)))
  let S := largeDegreePrimes (2^(u^6)) j
  have pr {p : ℕ} (hp : p∈S) := prime_of_mem_primeFactors (mem_filter.mp hp).1
  have dv {p : ℕ} (hp : p∈S) := dvd_of_mem_primeFactors (mem_filter.mp hp).1
  have ylarge : 2*u≤u^6 := by
    have m := Nat.mul_le_mul_left u (eq ▸ uLarge : 2≤u)
    exact (by nlinarith only [m] : 2*u≤u^2).trans (Nat.pow_le_pow_right up (by decide))
  have data := composite_order_packing (Y:=2^(u^6)) (r:=u) odd
    (fun p hp => outside_large_square a odd.pos jx (pr hp) (dv hp) (mem_filter.mp hp).2.le)
    (fun p hp => order_bound_outside_cover c odd.pos jx (pr hp) (odd.of_dvd_nat (dv hp)) (dv hp)
      (ylarge.trans ((Nat.le_log_iff_pow_le (by decide : 1<2) (pr hp).ne_zero).mpr (mem_filter.mp hp).2.le)))
    (fun p hp q hq ne => le_of_not_gt (fun bad => b (shifted_cover_witness odd.pos jx (pr hp) (pr hq) ne (dv hp) (dv hq) bad.le)))
  let z := S.card
  have nr := (order_scale_range (show 0<Nat.log 2 X by omega)).2
  rw [←eq] at nr
  have cost := degree_order_loss up (degree_large_prime_count odd.pos jx up nr)
  change j≤ smallPrimePart (2^(u^6)) j*2^((2*u+2)*z+2*u*z^2)*orderOf (2:ZMod j)^2 at data
  have packed : j≤2^(140001*u^7)*orderOf (2:ZMod j)^2 := by
    apply data.trans
    apply Nat.mul_le_mul_right
    calc _ ≤ 2^(u^7)*2^(140000*u^7) := Nat.mul_le_mul small (Nat.pow_le_pow_right (by decide) cost)
         _ = _ := by rw [←pow_add];congr 1;ring
  let v := degreeOrderScale (Nat.log 2 j)
  have uv : u≤2*v := eq ▸ order_scale_half_compare (by omega) high
  have thin : u≤u^7 := by simpa only [pow_one] using Nat.pow_le_pow_right up (by decide : 1≤7)
  have floor := Nat.pow_pos up (n:=7)
  have bound : 140001*u^7+2*u+13≤degreeLossExponent j := by
    change _≤18000000*v^7
    nlinarith only [thin,floor,Nat.pow_le_pow_left uv 7]
  exact ⟨140001*u^7,u,packed,d,bound⟩

theorem outside_order_exceptions {X j : ℕ} (odd : Odd j) (jx : j≤X)
    (nl : 2≤Nat.log 2 X) (uLarge : 2≤degreeOrderScale (Nat.log 2 X)) (high : Nat.log 2 X/2≤Nat.log 2 j)
    (u : ℕ) (eq : u=degreeOrderScale (Nat.log 2 X))
    (small : smallPrimePart (2^(u^6)) j≤2^(u^7))
    (outside : j∉orderExceptions X u) : nearSquareDegree j := by
  obtain ⟨B,r,ord,tau,loss⟩ := certificate_outside_order_exceptions odd jx nl uLarge high u eq small outside
  exact ⟨odd,(cost_square_from_order odd ord tau).trans
    (Nat.mul_le_mul_right j (Nat.pow_le_pow_right (by decide) (by omega)))⟩

#print axioms certificate_outside_order_exceptions

#print axioms outside_order_exceptions
end
end CunninghamChain.JonesFactorCounting
