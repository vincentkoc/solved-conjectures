import HosoyaSignedGcdLocalMass

/-! An empty unit pattern forces every exact prime witness to divide the test modulus. -/
namespace Arxiv.«2211.10788».SignedPrimeGcd
open Finset Filter Topology IndexDivisors PrimeGcdAtoms ShiftedGcdLaw CunninghamChain.PrimeSeedSieve
open SignedPrimeTails
open scoped Classical
noncomputable section

def witnesses (F : Finset Test) : Set ℕ := {p | p.Prime ∧ hit F p}

theorem witness_unit {F : Finset Test} {A p : ℕ} (ap : 0<A) (ret : A∣Nat.fib A)
    (pad : ∀ t∈F,t.k∣A) (hp : p∈witnesses F) (no : ¬p∣A) : p%A∈localUnits F A := by
  obtain ⟨pr,h⟩ := hp
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ ap),
    (Nat.mod_modEq p A).gcd_eq.trans (pr.coprime_iff_not_dvd.mpr no)⟩,?_⟩
  intro t ht
  rw [clipped_translate ap ret,(closed_period ret _ _ _).map_mod_nat,←clipped_translate ap ret,h t ht,Nat.gcd_eq_right (pad t ht)]

theorem exceptional_witness {F : Finset Test} {A p : ℕ} (ap : 0<A) (ret : A∣Nat.fib A)
    (pad : ∀ t∈F,t.k∣A) (none : ¬(localUnits F A).Nonempty) (hp : p∈witnesses F) : p∣A := by
  by_contra no
  exact none ⟨p%A,witness_unit ap ret pad hp no⟩

theorem infinite_local {F : Finset Test} {A : ℕ} (ap : 0<A) (ret : A∣Nat.fib A)
    (pad : ∀ t∈F,t.k∣A) (inf : (witnesses F).Infinite) : (localUnits F A).Nonempty := by
  by_contra none
  apply inf
  exact A.divisors.finite_toSet.subset fun p hp => Nat.mem_divisors.mpr ⟨exceptional_witness ap ret pad none hp,ap.ne'⟩

theorem positive_infinite (bv : BombieriVinogradov) {F : Finset Test} (ok : good F) (pos : 0 < mass F) :
    (witnesses F).Infinite := by
  intro fin
  let T := fin.toFinset
  have small (x) : (seeds F x).card≤T.card := by
    apply card_le_card
    intro p hp
    obtain ⟨hx,eq⟩ := mem_filter.mp hp
    exact fin.mem_toFinset.mpr ⟨(Nat.mem_primesLE.mp hx).2,eq⟩
  have top := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  have lim : Tendsto (fun x : ℕ => (T.card:ℝ)/x.primeCounting) atTop (𝓝 0) := tendsto_const_nhds.div_atTop top
  exact pos.not_ge (le_of_tendsto_of_tendsto' (mass_limit bv F ok) lim (fun x =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (small x)) (by positivity)))

def testModulus (F : Finset Test) := approximation F (signedShifts F).card 1

theorem testModulus_spec (F : Finset Test) (ok : good F) :
    0<testModulus F ∧ testModulus F∣Nat.fib (testModulus F) ∧
    (∀ q : ℕ,q.Prime → q≤(signedShifts F).card → q∣testModulus F) ∧ (∀ t∈F,t.k^2∣testModulus F) := by
  obtain ⟨ap,ret,_,pad,small⟩ := approximation_spec F ok (signedShifts F).card (A:=1) (by decide)
  refine ⟨ap,ret,?_,pad⟩
  intro q qp h
  apply small _ qp
  have lo := qp.two_le
  nlinarith

theorem joint_support_iff (bv : BombieriVinogradov) (F : Finset Test) (ok : good F) {A : ℕ}
    (ap : 0<A) (ret : A∣Nat.fib A) (covered : ∀ q : ℕ,q.Prime → q≤(signedShifts F).card → q∣A)
    (pad : ∀ t∈F,t.k^2∣A) :
    (0 < mass F ↔ (localUnits F A).Nonempty) ∧ ((witnesses F).Infinite ↔ (localUnits F A).Nonempty) := by
  have kd (t : Test) (ht : t∈F) := (dvd_pow_self t.k (by decide : (2:ℕ)≠0)).trans (pad t ht)
  have suff := local_positive bv F ok ap ret covered pad
  exact ⟨⟨fun h => infinite_local ap ret kd (positive_infinite bv ok h),suff⟩,
    ⟨infinite_local ap ret kd,fun h => positive_infinite bv ok (suff h)⟩⟩

theorem factorial_joint_test (bv : BombieriVinogradov) (F : Finset Test) (ok : good F) :
    (0 < mass F ↔ (localUnits F (testModulus F)).Nonempty) ∧
    ((witnesses F).Infinite ↔ (localUnits F (testModulus F)).Nonempty) := by
  obtain ⟨ap,ret,cover,pad⟩ := testModulus_spec F ok
  exact joint_support_iff bv F ok ap ret cover pad

#print axioms exceptional_witness
#print axioms testModulus_spec
#print axioms joint_support_iff
#print axioms factorial_joint_test
end
end Arxiv.«2211.10788».SignedPrimeGcd
