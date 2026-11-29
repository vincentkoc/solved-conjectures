import HosoyaJointPrimeResidues

/-! An empty unit pattern forces every exact prime witness to divide the test modulus. -/
namespace Arxiv.«2211.10788».JointPrimeGcd
open Finset Filter Topology IndexDivisors PrimeGcdAtoms ShiftedGcdLaw CunninghamChain.PrimeSeedSieve
open scoped Classical
noncomputable section

def witnesses (F : Finset Test) : Set ℕ := {p | p.Prime ∧ hit F p}

theorem witness_unit {F : Finset Test} {A p : ℕ} (ap : 0<A) (ret : A∣Nat.fib A)
    (pad : ∀ t∈F,t.k∣A) (hp : p∈witnesses F) (no : ¬p∣A) : p%A∈localUnits F A := by
  obtain ⟨pr,h⟩ := hp
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ ap),
    (Nat.mod_modEq p A).gcd_eq.trans (pr.coprime_iff_not_dvd.mpr no)⟩,?_⟩
  intro t ht
  rw [(closed_period ret t.c t.r t.d).map_mod_nat]
  exact local_of_hit pad h t ht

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

def testModulus (F : Finset Test) := (2*(max (shifts F).card (F.sup (fun t => t.k^2))+2)).factorial

theorem testModulus_spec (F : Finset Test) (ok : good F) :
    0<testModulus F ∧ testModulus F∣Nat.fib (testModulus F) ∧
    (∀ q : ℕ,q.Prime → q≤(shifts F).card → q∣testModulus F) ∧ (∀ t∈F,t.k^2∣testModulus F) := by
  refine ⟨Nat.factorial_pos _,even_factorial_dvd_fib _,?_,?_⟩
  · intro q pr small
    apply Nat.dvd_factorial pr.pos
    have := small.trans (le_max_left (shifts F).card (F.sup (fun t => t.k^2)))
    omega
  · intro t ht
    apply Nat.dvd_factorial (pow_pos (ok t ht).2 2)
    have := (le_sup (f:=fun t : Test => t.k^2) ht).trans (le_max_right (shifts F).card _)
    omega

#print axioms exceptional_witness
#print axioms testModulus_spec
end
end Arxiv.«2211.10788».JointPrimeGcd
