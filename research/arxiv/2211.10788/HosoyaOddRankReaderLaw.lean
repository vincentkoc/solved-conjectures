import HosoyaCompositeReaderMass
import HosoyaReaderPrimeEvent

/-! A positive prime density for common odd Fibonacci index moduli. -/
namespace Arxiv.«2211.10788».OddIndexReaders
open Polynomial Filter Topology OddHosoyaAction Erdos478 Erdos478.RootMoments Erdos478.FrobeniusCounts
open PrimeIndexSeparation
open scoped Classical
noncomputable section

theorem reader_mean (A : PrimeAverage) {m n : ℕ} [NeZero m] (odd : Odd n) (h5 : 5∣n) (hm : m∣n) :
    Tendsto (fun X => A.avg X (fun p => eventValue (readerEvent m n p))) atTop
      (𝓝 (m.totient/(2*(n.totient:ℝ)*m))) := by
  let : NeZero n := ⟨odd.pos.ne'⟩
  let K := FieldAt (4*n)
  let : NumberField K := ⟨⟩
  let : IsGalois ℚ K := { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal _ }
  let Z : Layer K (4*n) := Classical.choice (layer_exists (field_splits (Nat.mul_pos (by decide : 0<4) odd.pos)))
  let L : Layer K n := Z.atDivisor (r:=4) rfl
  let I := imaginarySign (imaginary Z) (imaginary_sq Z)
  let W := fun v : Motion n × ℤˣ => eventValue (motionTest hm v.1 v.2)
  have mean := observable_mean A (testPoly m n) K (tests_good hm Z) testWeight
  have eq (g : Aut K) : testWeight (fun j => fixed K (testPoly m n j) g)=W ((L.action.prod I) g) :=
    fixed_weight h5 hm Z g
  simp_rw [eq] at mean
  rw [LowGapAction.quotient_mean (L.action.prod I) (independent_imaginary Z odd h5) W,
    show uniform (Motion n × ℤˣ) W=_ from exact_mass hm] at mean
  apply CollisionLaw.mean_of_change A (b:=fun p => testWeight (fun j => primeRoots (testPoly m n j) p))
    (max 11 n) _ mean
  intro p large pr
  let : Fact p.Prime := ⟨pr⟩
  exact (prime_weight odd.pos large).symm

theorem unbounded_readers {m : ℕ} (odd : Odd m) (B : ℕ) :
    ∃ p>B, ∃ hp : p.Prime, 11<p ∧ IsSquare (5:ZMod p) ∧ ¬IsSquare (11:ZMod p) ∧
      m∣@fibonacciStepRank p 1 ⟨hp.ne_zero⟩ := by
  let : NeZero m := ⟨odd.pos.ne'⟩
  let n := 55*m
  have on : Odd n := (by decide : Odd 55).mul odd
  have h55 : 55∣n := dvd_mul_right ..
  have hm : m∣n := dvd_mul_left ..
  have h5 : 5∣n := (by decide : 5∣55).trans h55
  let A := mertensAverage
  have pos : 0 < m.totient/(2*(n.totient:ℝ)*m) := by
    have p1 := Nat.totient_pos.mpr odd.pos
    have p2 := Nat.totient_pos.mpr on.pos
    have p3 := odd.pos
    positivity
  obtain ⟨p,large,pr,hit⟩ : ∃ p>max 11 B, p.Prime ∧ readerEvent m n p := by
    by_contra! no
    have zero : Tendsto (fun X => A.avg X (fun p => eventValue (readerEvent m n p))) atTop (𝓝 0) := by
      apply CollisionLaw.mean_of_change A (b:=0) (max 11 B) _ (by simp)
      intro p above pr
      simp [eventValue,no p above pr]
    exact pos.ne' (tendsto_nhds_unique (reader_mean A on h5 hm) zero)
  let : Fact p.Prime := ⟨pr⟩
  exact ⟨p,by omega,pr,by omega,reader_spec (by omega) on h55 hm hit⟩

#print axioms reader_mean
#print axioms unbounded_readers
end
end Arxiv.«2211.10788».OddIndexReaders
