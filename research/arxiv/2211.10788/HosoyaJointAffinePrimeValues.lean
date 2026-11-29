import HosoyaJointPrimeSupport
import HosoyaPrimeAtomTwelve

/-! Necessary joint local condition for primality along one affine index.
One can use every nonnegative translate whose offset remains nonnegative. -/
namespace Arxiv.«2211.10788».JointPrimeGcd
open Finset IndexDivisors PrimeGcdAtoms ShiftedGcdLaw CunninghamChain.PrimeSeedSieve
open scoped Classical
noncomputable section

def affineTests (b d : ℕ) (C : Finset ℕ) : Finset Test := C.image fun c => ⟨c,b-d*c,d,1⟩

theorem prime_hits_affine {b d p : ℕ} (C : Finset ℕ) (dp : 0<d) (fits : ∀ c∈C,d*c≤b)
    (pr : p.Prime) (term : (lucasFibonacciSum (b+d*p)).Prime) : hit (affineTests b d C) p := by
  have inc : StrictMono lucasFibonacciSum := fun _ _ h =>
    Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.fib_mono h.le)) (Nat.fib_add_two_strictMono h)
  have lower (j : ℕ) : j<lucasFibonacciSum j := by
    induction j with
    | zero => decide
    | succ j ih => exact (Nat.succ_le_of_lt ih).trans_lt (inc (Nat.lt_succ_self j))
  intro t ht
  obtain ⟨c,hc,rfl⟩ := mem_image.mp ht
  change (p+c).gcd (lucasFibonacciSum (b-d*c+d*(p+c)))=1
  have eq : b-d*c+d*(p+c)=b+d*p := by rw [Nat.mul_add];have := fits c hc;omega
  rw [eq]
  have pos : 0<p+c := by have := pr.pos;omega
  have small : p+c<lucasFibonacciSum (b+d*p) := by
    apply lt_of_le_of_lt _ (lower _)
    have := Nat.mul_le_mul_right (p+c) dp
    rw [Nat.mul_add] at this
    have := fits c hc
    omega
  exact (term.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos small)).symm

theorem affine_obstruction {b d A : ℕ} (C : Finset ℕ) (dp : 0<d) (fits : ∀ c∈C,d*c≤b)
    (ap : 0<A) (ret : A∣Nat.fib A) (none : ¬(localUnits (affineTests b d C) A).Nonempty)
    {p : ℕ} (pr : p.Prime) (term : (lucasFibonacciSum (b+d*p)).Prime) : p∣A := by
  apply exceptional_witness ap ret (F:=affineTests b d C) _ none ⟨pr,prime_hits_affine C dp fits pr term⟩
  intro t ht
  obtain ⟨c,_,rfl⟩ := mem_image.mp ht
  exact one_dvd _

theorem infinitely_many_prime_values_require_joint_mass (bv : BombieriVinogradov) {b d : ℕ}
    (C : Finset ℕ) (dp : 0<d) (fits : ∀ c∈C,d*c≤b)
    (inf : {p : ℕ | p.Prime ∧ (lucasFibonacciSum (b+d*p)).Prime}.Infinite) :
    0 < mass (affineTests b d C) := by
  let F := affineTests b d C
  have ok : good F := by
    intro t ht
    obtain ⟨c,_,rfl⟩ := mem_image.mp ht
    exact ⟨dp,Nat.zero_lt_one⟩
  have wi : (witnesses F).Infinite := inf.mono fun p h => ⟨h.1,prime_hits_affine C dp fits h.1 h.2⟩
  obtain ⟨density,occur⟩ := factorial_joint_test bv F ok
  exact density.mpr (occur.mp wi)

#print axioms affine_obstruction
#print axioms infinitely_many_prime_values_require_joint_mass
end
end Arxiv.«2211.10788».JointPrimeGcd
