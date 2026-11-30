import HosoyaReaderCyclotomicRoots
import HosoyaReaderMotions
import HosoyaOddImaginarySign
import HosoyaPrimeRankWitness

/-! Cyclotomic splitting and all prime divisors of a prescribed odd modulus in one test. -/
namespace Arxiv.«2211.10788».OddIndexReaders
open Polynomial OddHosoyaAction DicksonModels Erdos478 Erdos478.FrobeniusCounts PrimeIndexSeparation
open scoped Classical
noncomputable section

abbrev Test (m : ℕ) := Bool ⊕ ↥m.primeFactors

def testPoly (m n : ℕ) : Test m → ℤ[X] :=
  Sum.elim (fun b => cyclotomic (if b then 4 else n) ℤ) (fun q => model ℤ q.val false)

def eventValue (P : Prop) : ℝ := if P then 1 else 0

def testWeight {m : ℕ} (v : Test m → ℕ) : ℝ :=
  eventValue (0<v (.inl false) ∧ v (.inl true)=0 ∧ ∀ q : ↥m.primeFactors, v (.inr q)≠q.val)

def motionTest {m n : ℕ} (hm : m∣n) (M : Motion n) (sign : ℤˣ) : Prop :=
  M.slope=1 ∧ sign≠1 ∧ ∀ q : ↥m.primeFactors,
    ZMod.castHom ((Nat.dvd_of_mem_primeFactors q.property).trans hm) (ZMod q.val) M.source≠0

variable {K : Type*} [Field K] [Algebra ℚ K] {m n : ℕ} [NeZero n]
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

private theorem primitive_i (Z : Layer K (4*n)) : IsPrimitiveRoot (imaginary Z) 4 :=
  Z.primitive.pow (Nat.mul_pos (by decide : 0<4) (NeZero.pos n)) (Nat.mul_comm 4 n)

theorem tests_good (hm : m∣n) (Z : Layer K (4*n)) (j : Test m) :
    CollisionLaw.Good (testPoly m n j) ∧ ((testPoly m n j).map (Int.castRingHom K)).Splits := by
  let L : Layer K n := Z.atDivisor (r:=4) rfl
  rcases j with b|q
  · cases b
    · exact cyclotomic_good L.primitive
    · exact cyclotomic_good (primitive_i Z)
  · let : NeZero q.val := ⟨(Nat.prime_of_mem_primeFactors q.property).ne_zero⟩
    let low := L.atDivisor (Nat.div_mul_cancel ((Nat.dvd_of_mem_primeFactors q.property).trans hm))
    have pos := NeZero.pos q.val
    refine ⟨⟨(model_degree ℤ pos false).monic,(model_degree ℤ pos false).natDegree_eq.symm ▸ pos,?_⟩,?_⟩
    · change ((model ℤ q.val false).map _).Separable
      rw [model_map];exact model_separable pos false
    · change ((model ℤ q.val false).map _).Splits
      rw [model_map];exact low.model_splits false

theorem fixed_weight (h5 : 5∣n) (hm : m∣n) (Z : Layer K (4*n)) (g : Aut K) :
    let L : Layer K n := Z.atDivisor (r:=4) rfl
    testWeight (fun j => fixed K (testPoly m n j) g)=
      eventValue (motionTest hm (L.action g) (imaginarySign (imaginary Z) (imaginary_sq Z) g)) := by
  let L : Layer K n := Z.atDivisor (r:=4) rfl
  have cyc := (cyclotomic_fixed L.primitive g).trans (fixes_phase_iff L h5 g)
  have im : fixed K (cyclotomic 4 ℤ) g=0 ↔ imaginarySign (imaginary Z) (imaginary_sq Z) g≠1 := by
    rw [show (fixed K (cyclotomic 4 ℤ) g=0) ↔ ¬0<fixed K (cyclotomic 4 ℤ) g by omega,cyclotomic_fixed (primitive_i Z) g,imaginarySign_apply]
    split <;> simp_all
  apply congrArg eventValue
  apply propext
  change (0<fixed K (cyclotomic n ℤ) g ∧ fixed K (cyclotomic 4 ℤ) g=0 ∧
        ∀ q : ↥m.primeFactors, fixed K (testPoly m n (.inr q)) g≠q.val) ↔
      motionTest hm (L.action g) (imaginarySign (imaginary Z) (imaginary_sq Z) g)
  unfold motionTest
  rw [cyc,im]
  by_cases slope : (L.action g).slope=1
  · have eq (q : ↥m.primeFactors) :
        fixed K (testPoly m n (.inr q)) g=q.val ↔
        ZMod.castHom ((Nat.dvd_of_mem_primeFactors q.property).trans hm) (ZMod q.val) (L.action g).source=0 := by
      let : NeZero q.val := ⟨(Nat.prime_of_mem_primeFactors q.property).ne_zero⟩
      let d := (Nat.dvd_of_mem_primeFactors q.property).trans hm
      let low := L.atDivisor (Nat.div_mul_cancel d)
      change fixed K (model ℤ q.val false) g = q.val ↔ _
      rw [low.fixed_count,show low.action g=(L.action g).reduce d from L.action_reduce (Nat.div_mul_cancel d) d g]
      exact translation_fixed_iff d _ slope
    exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun q => not_congr (eq q)
  · simp [slope]

#print axioms tests_good
#print axioms fixed_weight
end
end Arxiv.«2211.10788».OddIndexReaders
