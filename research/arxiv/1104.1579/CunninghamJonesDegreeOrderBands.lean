import CunninghamJonesShortBinaryOrders
import CunninghamJonesShiftedDivisorSums

/-! Dyadic bounds for multiples of primes with order smaller than the square-root scale. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Nat
open scoped Classical
noncomputable section

def lowOrderPrimes (X r h : ℕ) := (primesLE X).filter fun p =>
  Odd p ∧ 2^(2*h)≤p ∧ orderOf (2:ZMod p)≤2^(h-r)

def lowOrderBand (X r h : ℕ) := (lowOrderPrimes X r h).biUnion (positiveMultiples X)

def lowOrderCover (X r : ℕ) := (Icc r (Nat.log 2 X)).biUnion (lowOrderBand X r)

theorem low_band_count {r h : ℕ} (rh : r≤h) (X : ℕ) :
    2^(2*r)*(lowOrderBand X r h).card≤X := by
  let S := lowOrderPrimes X r h
  have count : S.card≤(2^(h-r))^2 := by
    simpa using weighted_short_orders S 1 (2^(h-r)) (fun p hp => by
      obtain ⟨mem,odd,_,sl⟩ := mem_filter.mp hp
      have pr := prime_of_mem_primesLE mem
      exact ⟨pr,odd,pr.two_le,sl⟩)
  have term (p : ℕ) (hp : p∈S) : (positiveMultiples X p).card≤X/2^(2*h) := by
    unfold positiveMultiples
    rw [Nat.card_multiples']
    exact Nat.div_le_div_left (mem_filter.mp hp).2.2.1 (by positivity)
  have b : (lowOrderBand X r h).card≤(2^(h-r))^2*(X/2^(2*h)) := by
    have y := (card_biUnion_le (s:=S) (t:=positiveMultiples X)).trans (sum_le_sum term)
    rw [sum_const,nsmul_eq_mul] at y
    exact y.trans (Nat.mul_le_mul_right _ count)
  have powers : 2^(2*r)*(2^(h-r))^2=(2:ℕ)^(2*h) := by
    rw [←pow_mul,←pow_add];congr 1;omega
  calc
    _ ≤ 2^(2*r)*((2^(h-r))^2*(X/2^(2*h))) := Nat.mul_le_mul_left _ b
    _ = X/2^(2*h)*2^(2*h) := by rw [←mul_assoc,powers,mul_comm]
    _ ≤ X := Nat.div_mul_le_self ..

theorem low_order_cover_count (X r : ℕ) :
    2^(2*r)*(lowOrderCover X r).card≤(Nat.log 2 X+1)*X := by
  have cnt := card_biUnion_le (s:=Icc r (Nat.log 2 X)) (t:=lowOrderBand X r)
  have c := Nat.mul_le_mul_left (2^(2*r)) cnt
  rw [mul_sum] at c
  have sum := sum_le_sum (s:=Icc r (Nat.log 2 X)) (fun h hh => low_band_count (mem_Icc.mp hh).1 X)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc] at sum
  exact c.trans (sum.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..)))

theorem order_bound_outside_cover {X r j p : ℕ} (outside : j∉lowOrderCover X r)
    (jp : 0<j) (jx : j≤X) (pr : p.Prime) (odd : Odd p) (dvd : p∣j)
    (large : 2*r≤Nat.log 2 p) : p≤2^(2*r+2)*orderOf (2:ZMod p)^2 := by
  let h := Nat.log 2 p/2
  have rh : r≤h := by dsimp [h];omega
  have hx : h≤Nat.log 2 X := (Nat.div_le_self ..).trans (Nat.log_mono_right ((Nat.le_of_dvd jp dvd).trans jx))
  have lo : 2^(2*h)≤p := (Nat.pow_le_pow_right (by decide) (by dsimp [h];omega)).trans (Nat.pow_log_le_self 2 pr.ne_zero)
  have rt : 2^(h-r)<orderOf (2:ZMod p) := by
    by_contra! small
    apply outside
    refine mem_biUnion.mpr ⟨h,mem_Icc.mpr ⟨rh,hx⟩,mem_biUnion.mpr ⟨p,?_,?_⟩⟩
    · exact mem_filter.mpr ⟨(Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd jp dvd).trans jx,pr⟩),odd,lo,small⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),jp.ne',dvd⟩
  calc
    p ≤ 2^(Nat.log 2 p+1) := (Nat.lt_pow_succ_log_self (by decide) p).le
    _ ≤ 2^(2*h+2) := Nat.pow_le_pow_right (by decide) (by dsimp [h];omega)
    _ = 2^(2*r+2)*(2^(h-r))^2 := by rw [←pow_mul,←pow_add];congr 1;omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rt.le 2)

#print axioms low_order_cover_count
#print axioms order_bound_outside_cover
end
end CunninghamChain.JonesFactorCounting
