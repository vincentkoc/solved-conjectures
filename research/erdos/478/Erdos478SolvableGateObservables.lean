import Erdos478ConditionedGapWealth
import Erdos478PrimePrefixCrossings

/-! Actual prime observations of a conditioning polynomial and all gap
counts have the joint law of fixed-point counts in a common normal field. -/
namespace Erdos478.SolvableConditioning
open Polynomial Finset Filter Topology BinaryGap FirstCollision FrobeniusCounts StoppedGaps
  ConditionalGaps RootMoments SplittingDensity GapDensity GapSieve GapVariance CollisionLaw
open scoped Classical
noncomputable section

def markedFamily (q : ℤ[X]) (s : Finset Nat.Primes) : Option s → ℤ[X]
  | none => q
  | some i => gap i.val.val

variable (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K] [FiniteDimensional ℚ K]

theorem joint_marked_mean (A : PrimeAverage) (q : ℤ[X]) (hq : Good q)
    (sq : (q.map (Int.castRingHom K)).Splits)
    (s : Finset Nat.Primes) (split : ∀ i∈s,((rationalGap i.val).map (algebraMap ℚ K)).Splits)
    (w : ℕ → (s → ℕ) → ℝ) :
    Tendsto (fun X => A.avg X (fun p => w (primeRoots q p) (fun i => (endpoints i.val.val p).card)))
      atTop (𝓝 (uniform (Aut K) (fun g => w (fixed K q g) (fun i => count K i.val g)))) := by
  have good (i : Option s) : Good (markedFamily q s i) ∧
      ((markedFamily q s i).map (Int.castRingHom K)).Splits := by
    cases i with
    | none => exact ⟨hq,sq⟩
    | some i =>
      have h := GapVariance.gap_degree i.val
      refine ⟨⟨h.monic,h.natDegree_eq.symm ▸ i.val.prop.pos,(gap_irr i.val).separable⟩,?_⟩
      simpa [markedFamily,gap,rationalGap] using split i.val i.prop
  have raw := observable_mean A (markedFamily q s) K good (fun x => w (x none) (fun i => x (some i)))
  simp_rw [count_eq]
  apply mean_of_change A (b:=fun p => w (primeRoots q p) (fun i => primeRoots (gap i.val.val) p))
    (s.sup (fun i => cutoff i.val)) _ raw
  intro p hp pp
  congr 1
  funext i
  exact endpoint_roots i.val.prop.two_le pp ((le_sup i.prop).trans_lt hp)

theorem marked_crossing_limit (pit : DegreeOnePrimeIdealTheorem) (q : ℤ[X]) (hq : Good q)
    (sq : (q.map (Int.castRingHom K)).Splits) (P : ℕ → Prop) (f : Schedule) (T : ℕ)
    (split : ∀ i<T,((rationalGap (f i).val).map (algebraMap ℚ K)).Splits)
    (z : Stakes) (pred : predictable z) (c : ℝ) :
    Tendsto (fun X => fraction X (fun p => P (primeRoots q p) ∧ crossed c z (endpointHistory f p) T))
      atTop (𝓝 (uniform (Aut K) (fun g => if P (fixed K q g) ∧ crossed c z (fixedHistory K f g) T
        then (1:ℝ) else 0))) := by
  let s := window f T
  let mark (m : ℕ) (h : History) : ℝ := if P m ∧ crossed c z h T then 1 else 0
  let w (m : ℕ) (x : s → ℕ) := mark m (readHistory f T x)
  have agree (m : ℕ) (h : Nat.Primes → ℕ) :
      w m (fun i => h i.val)=mark m (fun j => h (f j)) := by
    have eq := crossed_congr pred c (readHistory f T (fun i => h i.val)) (fun j => h (f j)) T
      (fun i hi => by simp [readHistory,hi])
    change (if P m ∧ crossed c z (readHistory f T (fun i => h i.val)) T then (1:ℝ) else 0)=
      (if P m ∧ crossed c z (fun j => h (f j)) T then 1 else 0)
    exact if_congr (and_congr_right (fun _ => eq)) rfl rfl
  have all (i : Nat.Primes) (hi : i∈s) : ((rationalGap i.val).map (algebraMap ℚ K)).Splits := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact split j (mem_range.mp hj)
  have h := joint_marked_mean K (countingAverage pit) q hq sq s all w
  have actual (p : ℕ) : w (primeRoots q p) (fun i => (endpoints i.val.val p).card)=
      mark (primeRoots q p) (endpointHistory f p) := agree _ (fun i => (endpoints i.val p).card)
  have group (g : Aut K) : w (fixed K q g) (fun i => count K i.val g)=
      mark (fixed K q g) (fixedHistory K f g) := agree _ (fun i => count K i g)
  simp_rw [actual,group] at h
  apply h.congr
  intro X
  exact ordinary_eq X _

#print axioms markedFamily
#print axioms joint_marked_mean
#print axioms marked_crossing_limit
end
end Erdos478.SolvableConditioning
