import Erdos478ConditionalPolynomialTests
import Mathlib.NumberTheory.Cyclotomic.Gal

/-! Conditioning on complete cyclotomic splitting is the progression condition at
the observation prime. Its positive density supplies the relative denominator. -/
namespace Erdos478.SolvableConditioning
open Polynomial Finset Filter Topology BinaryGap FrobeniusCounts RootMoments SplittingDensity GapSieve GapDensity CollisionLaw
open scoped Classical Cyclotomic
noncomputable section

theorem full_primeRoots_iff {q : ℤ[X]} (hq : Good q) {p : ℕ} [Fact p.Prime]
    (hp : (q.resultant q.derivative).natAbs<p) :
    primeRoots q p=q.natDegree ↔ (q.map (Int.castRingHom (ZMod p))).Splits := by
  let F := q.map (Int.castRingHom (ZMod p))
  have sep := GapFamilies.separable_mod_above_resultant q hq.2.1.ne' hq.2.2 hp
  have count : primeRoots q p=F.roots.card := by
    exact_mod_cast (show (primeRoots q p:ℝ)=(F.roots.card:ℝ) from count_roots q hq.1 p sep)
  rw [count,splits_iff_card_roots,hq.1.natDegree_map]

theorem cyclotomic_good {m : ℕ} (hm : 0<m) : Good (cyclotomic m ℤ) :=
  ⟨cyclotomic.monic ..,by rw [natDegree_cyclotomic]; exact Nat.totient_pos.mpr hm,
    by rw [map_cyclotomic]; exact (cyclotomic.irreducible_rat hm).separable⟩

theorem cyclotomic_solvable {m : ℕ} (hm : 0<m) : Group.IsSolvable (rationalSide (cyclotomic m ℤ)).Gal := by
  rw [rationalSide,map_cyclotomic]
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero (m:ℚ) := ⟨by exact_mod_cast hm.ne'⟩
  let : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) := CyclotomicField.isCyclotomicExtension m ℚ
  let e := galCyclotomicEquivUnitsZMod (n:=m) (K:=ℚ) (L:=CyclotomicField m ℚ) (cyclotomic.irreducible_rat hm)
  exact Group.isSolvable_of_comm (fun g h => e.injective (by simp [mul_comm]))

theorem progression_root_test {m : ℕ} (hm : 0<m) :
    ∃ N : ℕ,∀ p,N<p → p.Prime → (m∣p-1 ↔ primeRoots (cyclotomic m ℤ) p=(cyclotomic m ℤ).natDegree) := by
  let q := cyclotomic m ℤ
  refine ⟨max m (q.resultant q.derivative).natAbs,?_⟩
  intro p hp pp
  let : Fact p.Prime := ⟨pp⟩
  have split := test_iff (S:=∅) hm ((le_max_left ..).trans_lt hp) (by simp)
  rw [full_primeRoots_iff (cyclotomic_good hm) ((le_max_right ..).trans_lt hp)]
  simpa [test,factors,complete] using split.symm

theorem progression_density (pit : DegreeOnePrimeIdealTheorem) {m : ℕ} (hm : 0<m) :
    Tendsto (fun X => fraction X (fun p => m∣p-1)) atTop (𝓝 (splitDensity m ∅)) := by
  have h := complete_mean (countingAverage pit) (S:=∅) hm (by simp)
  apply h.congr
  intro X
  change ordinary X (event (complete m ∅))=_
  rw [← ordinary_eq X (fun p => m∣p-1)]
  congr 1
  funext p
  simp [event,complete]

def progression (pit : DegreeOnePrimeIdealTheorem) (m : ℕ) (hm : 0<m) : PrimeCondition where
  poly := cyclotomic m ℤ
  good := cyclotomic_good hm
  solvable := cyclotomic_solvable hm
  test := fun n => n=(cyclotomic m ℤ).natDegree
  accept := fun p => m∣p-1
  agreement := progression_root_test hm
  density := splitDensity m ∅
  positive := inv_pos.mpr (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=SplitField (test m ∅))))
  limit := progression_density pit hm

#print axioms full_primeRoots_iff
#print axioms cyclotomic_good
#print axioms cyclotomic_solvable
#print axioms progression_root_test
#print axioms progression_density
#print axioms progression
end
end Erdos478.SolvableConditioning
