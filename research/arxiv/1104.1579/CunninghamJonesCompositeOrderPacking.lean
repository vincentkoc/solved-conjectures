import CunninghamJonesSmallPrimeParts
import CunninghamJonesOrderProductLoss
import CunninghamJonesDegreeOrderBands

/-! Combining all large prime factors into an order bound for a composite degree. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Nat
open scoped Classical
noncomputable section

def largeDegreePrimes (Y j : ℕ) := j.primeFactors.filter (Y<·)

theorem composite_order_packing {j Y r : ℕ} (odd : Odd j)
    (single : ∀ p∈largeDegreePrimes Y j,j.factorization p=1)
    (perPrime : ∀ p∈largeDegreePrimes Y j,p≤2^(2*r+2)*orderOf (2:ZMod p)^2)
    (overlap : ∀ p∈largeDegreePrimes Y j,∀ q∈largeDegreePrimes Y j,p≠q → (p-1).gcd (q-1)≤2^r) :
    let c := (largeDegreePrimes Y j).card
    j≤smallPrimePart Y j*2^((2*r+2)*c+2*r*c^2)*orderOf (2:ZMod j)^2 := by
  let S := largeDegreePrimes Y j
  let f := fun p : ℕ => orderOf (2:ZMod p)
  let O := orderOf (2:ZMod j)
  let c := S.card
  have pj {p} (h : p∈S) := Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1
  have prime {p} (h : p∈S) := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have positive {m : ℕ} (od : Odd m) : 0<orderOf (2:ZMod m) := by
    have hp := orderOf_pos (ZMod.unitOfCoprime 2 od.coprime_two_left)
    simpa [←orderOf_units,ZMod.coe_unitOfCoprime] using hp
  have fermat {p} (h : p∈S) : f p∣p-1 := by
    let : Fact p.Prime := ⟨prime h⟩
    have od := odd.of_dvd_nat (pj h)
    have nz : (2:ZMod p)≠0 := by
      have dot := (ZMod.unitOfCoprime 2 od.coprime_two_left).ne_zero
      simpa [ZMod.coe_unitOfCoprime] using dot
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have pair (p) (hp : p∈S) (q) (hq : q∈S) (ne : p≠q) : (f p).gcd (f q)≤2^r := by
    have dp : 0<(p-1).gcd (q-1) := Nat.gcd_pos_of_pos_left _ (by have := (prime hp).two_le;omega)
    exact (Nat.le_of_dvd dp (gcd_dvd_gcd (fermat hp) (fermat hq))).trans (overlap p hp q hq ne)
  have joint : S.lcm f∣O := by
    apply Finset.lcm_dvd
    intro p hp
    have mo := orderOf_map_dvd (ZMod.castHom (pj hp) (ZMod p)).toMonoidHom (2:ZMod j)
    have eq : (ZMod.castHom (pj hp) (ZMod p)).toMonoidHom (2:ZMod j)=(2:ZMod p) := map_ofNat (ZMod.castHom (pj hp) (ZMod p)) 2
    simpa only [eq,f,O] using mo
  have pack : S.prod f≤O*(2^r)^(c^2) := (order_product_lcm_loss S f (by positivity : 0<2^r)
    (fun p hp => positive (odd.of_dvd_nat (pj hp))) pair).trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd (positive odd) joint))
  have piece : (∏ p∈S,p)≤(2^(2*r+2))^c*(S.prod f)^2 := by
    have b := prod_le_prod' (s:=S) (f:=id) (g:=fun p => 2^(2*r+2)*(f p)^2) perPrime
    simpa only [id_eq,c,prod_mul_distrib,prod_const,←Finset.prod_pow] using b
  have split : smallPrimePart Y j*(∏ p∈S,p)=j := by
    have e := small_large_product odd.pos.ne' Y
    change smallPrimePart Y j*S.prod (fun p => p^j.factorization p)=j at e
    exact (congrArg (fun n => smallPrimePart Y j*n)
      (prod_congr rfl (fun p hp => (by simp [single p hp] : p=p^j.factorization p)))).trans e
  change j≤smallPrimePart Y j*2^((2*r+2)*c+2*r*c^2)*O^2
  calc
    j = smallPrimePart Y j*(∏ p∈S,p) := split.symm
    _ ≤ smallPrimePart Y j*((2^(2*r+2))^c*(O*(2^r)^(c^2))^2) :=
      Nat.mul_le_mul_left _ (piece.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pack 2)))
    _ = _ := by
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,pow_add]
      rw [show r*(c^2*2)=2*r*c^2 by ring]
      ring

#print axioms composite_order_packing
end
end CunninghamChain.JonesFactorCounting
