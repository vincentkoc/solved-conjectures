import ThetaLargePrimePackingObstruction
import ThetaDyadicTripleConductors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Associated

/-! All products of a fixed number of distinct primes in one dyadic band are distinct missing conductors. -/
open Finset
namespace Arxiv.«2501.03234».ThetaFixedOrderPrimeProducts
open ThetaFixedOrderConductorPacking (fits)
open ThetaDyadicTripleConductors (band mem_band)
def product (s : Finset ℕ) := ∏ p∈s,p
def family (k x : ℕ) := ((band 1 x).powersetCard k).image product

lemma factors {k x : ℕ} {s : Finset ℕ} (m : s∈(band 1 x).powersetCard k) :
    (product s).primeFactors=s :=
  Nat.primeFactors_prod (fun _ hp => (mem_band.mp ((mem_powersetCard.mp m).1 hp)).1)

theorem count (k x : ℕ) : (family k x).card=(band 1 x).card.choose k := by
  rw [family,card_image_of_injOn,card_powersetCard]
  intro s hs t ht eq
  rw [←factors hs,←factors ht,eq]

theorem properties {r H x q : ℕ} (lo : H.sqrt≤x) (hi : 2*x≤H) (start : 2≤x)
    (m : q∈family (r+1) x) : Odd q ∧ 1<q ∧ q∣Nat.lcmUpto H ∧ ¬fits r H q ∧ q≤(2*x)^(r+1) := by
  classical
  obtain ⟨s,hs,rfl⟩ := mem_image.mp m
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hs
  have bounds (p : ℕ) (hp : p∈s) : p.Prime ∧ x<p ∧ p≤2*x := by
    simpa only [one_mul,mul_one] using mem_band.mp (sub hp)
  have qpos : 0<product s := prod_pos (fun p hp => (bounds p hp).1.pos)
  have sep : Odd (product s) := by
    by_contra nonodd
    have dvd : 2∣product s := (Nat.not_odd_iff_even.mp nonodd).two_dvd
    have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd,qpos.ne'⟩
    rw [factors hs] at mem
    have := (bounds 2 mem).2.1
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0< s.card by omega)
  have dv (p : ℕ) (hp : p∈s) : p∣product s := dvd_prod_of_mem (f:=id) hp
  refine ⟨sep,(bounds a ha).1.one_lt.trans_le (Nat.le_of_dvd qpos (dv a ha)),?_,?_,?_⟩
  · exact prod_primes_dvd _ (fun p hp => (bounds p hp).1.prime) (fun p hp =>
      dvd_lcm (f:=id) (mem_Icc.mpr ⟨(bounds p hp).1.pos,(bounds p hp).2.2.trans hi⟩))
  · intro fit
    have le := ThetaLargePrimePackingObstruction.count fit s (fun p hp =>
      ⟨(bounds p hp).1,lo.trans_lt (bounds p hp).2.1,dv p hp⟩)
    omega
  · calc product s≤∏ _p∈s,2*x := prod_le_prod' (fun p hp => (bounds p hp).2.2)
         _=(2*x)^(r+1) := by rw [prod_const,size]

end Arxiv.«2501.03234».ThetaFixedOrderPrimeProducts
#print axioms Arxiv.«2501.03234».ThetaFixedOrderPrimeProducts.count
#print axioms Arxiv.«2501.03234».ThetaFixedOrderPrimeProducts.properties
