import HosoyaPrimeAtomObstruction
import HosoyaPrimeAtomFrequencies
import HosoyaEvenFactorialReturns

/-! The finite local test and its exceptional primes. -/
namespace Arxiv.«2211.10788».PrimeGcdAtoms
open Finset Filter Topology IndexDivisors ShiftedGcdLaw
open CunninghamChain.PrimeSeedSieve
open scoped Classical
noncomputable section

def admissible (A c r d k : ℕ) := ((range A).filter fun a => a.Coprime A ∧ clipped A c r d a=k)

def witnesses (c r d k : ℕ) : Set ℕ := {p | p.Prime ∧ value c r d p=k}

theorem no_local_witness {A c r d k : ℕ} (ap : 0<A) (ret : A∣Nat.fib A) (kd : k∣A)
    (none : ¬(admissible A c r d k).Nonempty) {p : ℕ} (hp : p∈witnesses c r d k) : p∣A := by
  obtain ⟨pr,eq⟩ := hp
  by_contra no
  have unit := pr.coprime_iff_not_dvd.mpr no
  apply none
  refine ⟨p%A,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ ap),?_,?_⟩⟩
  · exact (Nat.mod_modEq p A).gcd_eq.trans unit
  · rw [(closed_period ret c r d).map_mod_nat,clipped,eq,Nat.gcd_eq_right kd]

theorem positive_infinite (bv : BombieriVinogradov) {c r d k : ℕ} (dp : 0<d)
    (pos : 0<law c r d k) : (witnesses c r d k).Infinite := by
  intro fin
  let T := fin.toFinset
  have small (x) : (exactSeeds x c r d k).card≤T.card := by
    apply card_le_card
    intro p hp
    obtain ⟨hx,eq⟩ := mem_filter.mp hp
    exact fin.mem_toFinset.mpr ⟨(Nat.mem_primesLE.mp hx).2,eq⟩
  have top := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  have lim : Tendsto (fun x : ℕ => (T.card:ℝ)/x.primeCounting) atTop (𝓝 0) := tendsto_const_nhds.div_atTop top
  exact pos.not_ge (le_of_tendsto_of_tendsto' (atom_frequency bv c r d k dp) lim (fun x =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (small x)) (by positivity)))

theorem infinite_admissible {A c r d k : ℕ} (ap : 0<A) (ret : A∣Nat.fib A) (kd : k∣A)
    (inf : (witnesses c r d k).Infinite) : (admissible A c r d k).Nonempty := by
  by_contra no
  apply inf
  exact (A.divisors.finite_toSet).subset fun p hp =>
    Nat.mem_divisors.mpr ⟨no_local_witness ap ret kd no hp,ap.ne'⟩

def testModulus (k : ℕ) := (2*(k^2+2)).factorial

theorem testModulus_spec {k : ℕ} (kp : 0<k) :
    0<testModulus k ∧ testModulus k∣Nat.fib (testModulus k) ∧ 2∣testModulus k ∧ k^2∣testModulus k :=
  ⟨Nat.factorial_pos _,even_factorial_dvd_fib _,Nat.dvd_factorial (by decide) (by omega),
   Nat.dvd_factorial (pow_pos kp 2) (by omega)⟩

#print axioms no_local_witness
#print axioms positive_infinite
#print axioms infinite_admissible
#print axioms testModulus_spec
end
end Arxiv.«2211.10788».PrimeGcdAtoms
