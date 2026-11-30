import Erdos478PredictableGapTests
import Erdos478GapObservableLaw
import Erdos478SieveProportions

/-! Natural densities of first-crossing events for actual factorial endpoints. -/

namespace Erdos478.StoppedGaps
open Finset Filter Topology Polynomial BinaryGap ConditionalGaps FrobeniusCounts GapDensity
  GapSieve SplittingDensity RootMoments
open scoped Classical
noncomputable section

def window (f : Schedule) (T : ℕ) := (range T).image f

def readHistory (f : Schedule) (T : ℕ) (x : window f T → ℕ) : History := fun i =>
  if h : i<T then x ⟨f i,mem_image_of_mem f (mem_range.mpr h)⟩ else 0

def endpointHistory (f : Schedule) (p : ℕ) : History :=
  fun i => (endpoints (f i).val p).card

def crossingLaw (f : Schedule) (T : ℕ) (B : ℝ) (z : Stakes) : ℝ :=
  let K := CommonField (window f T)
  uniform (Aut K) (fun g => if crossed B z (fixedHistory K f g) T then 1 else 0)

/-- Existence of the prime density uses only predictability, including for
a schedule whose lengths do not satisfy the digit certificate. -/
theorem crossing_limit (pit : DegreeOnePrimeIdealTheorem) (f : Schedule) (T : ℕ)
    (B : ℝ) (z : Stakes) (pred : predictable z) :
    Tendsto (fun X => fraction X (fun p => crossed B z (endpointHistory f p) T))
      atTop (𝓝 (crossingLaw f T B z)) := by
  let s := window f T
  let K := CommonField s
  let mark (x : History) : ℝ := if crossed B z x T then 1 else 0
  let w (x : s → ℕ) := mark (readHistory f T x)
  have truncate (x : Nat.Primes → ℕ) :
      w (fun i => x i.val)=mark (fun j => x (f j)) := by
    have eq := crossed_congr pred B (readHistory f T (fun i => x i.val)) (fun j => x (f j)) T
      (fun i hi => by simp [readHistory,hi])
    change (if crossed B z (readHistory f T (fun i => x i.val)) T then (1:ℝ) else 0) = _
    by_cases h : crossed B z (fun j => x (f j)) T
    · exact (if_pos (eq.mpr h)).trans (if_pos h).symm
    · exact (if_neg (fun h' => h (eq.mp h'))).trans (if_neg h).symm
  have h := endpoint_mean (countingAverage pit) s w
  have actual : (fun p => w (fun i => (endpoints i.val.val p).card)) =
      fun p => mark (endpointHistory f p) := by
    funext p
    exact truncate (fun i => (endpoints i.val p).card)
  have group : (fun g : Aut K => w (fun i => count K i.val g)) =
      fun g => mark (fixedHistory K f g) := by
    funext g
    exact truncate (fun i => count K i g)
  rw [actual,group] at h
  apply h.congr
  intro X
  exact ordinary_eq X _

theorem crossing_bound (f : Schedule) (T : ℕ) (ord : ordered f T)
    (obs : ∀ i<T, obstructed (f i).val) (z : Stakes) (pred : predictable z)
    (hz : legal z) {B : ℝ} (pos : 0<B) : crossingLaw f T B z ≤ 1/B := by
  let s := window f T
  let K := CommonField s
  let : Normal ℚ K := SplittingField.instNormal (familyPoly s)
  exact uniform_crossing K f T ord obs
    (fun i hi => common_splits (mem_image_of_mem f (mem_range.mpr hi))) z pred hz pos

#print axioms window
#print axioms readHistory
#print axioms endpointHistory
#print axioms crossingLaw
#print axioms crossing_limit
#print axioms crossing_bound
end
end Erdos478.StoppedGaps
