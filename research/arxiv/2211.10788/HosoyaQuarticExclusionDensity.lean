import HosoyaQuarticPrimeTests
import HosoyaQuarticCubicIndependence

/-! The joint prime law of the quadratic, cubic and quartic Hosoya divisor tests. -/
namespace Arxiv.«2211.10788».QuarticTests
open Polynomial Finset Filter Topology Erdos478 Erdos478.FrobeniusCounts
open Erdos478.CollisionLaw Erdos478.RootMoments DicksonDivisors
open scoped Classical
noncomputable section

def outcomes (v : Bool → Bool → Bool → ℝ) (p : ℕ) : ℝ :=
  v (decide (cubicObstruction p)) (decide (JointExclusion.quadraticObstruction p))
    (decide (quarticObstruction p))

def jointTable (v : Bool → Bool → Bool → ℝ) : ℝ :=
  (8*signTable (v false)+signTable (v true))/9

local instance : Normal ℚ FieldOfTests := SplittingField.instNormal productPoly

private def fieldCounts (g : Aut FieldOfTests) (i : Test) := fixed FieldOfTests (form ℤ i) g
private def cubicWeight (c : Bool) (x y : ℕ) : ℝ := if decide (0<x ∧ y=0)=c then 1 else 0
private def weight (c : Bool) (xs : Test → ℕ) := cubicWeight c (xs .sourceCubic) (xs .targetCubic)
private def chance (c : Bool) : ℝ := if c then 1/9 else 8/9

private lemma all_good (i : Test) :
    Good (form ℤ i) ∧ ((form ℤ i).map (Int.castRingHom FieldOfTests)).Splits := by
  refine ⟨⟨form_monic _ _,?_,?_⟩,?_⟩
  · rw [form_degree]; cases i <;> decide
  · rw [form_map]; exact form_separable _ _ (rational_regular i)
  · rw [form_map]; exact form_splits i

private theorem cubic_marginal (A : PrimeAverage) (c : Bool) :
    uniform (Aut FieldOfTests) (fun g => weight c (fieldCounts g)) = chance c := by
  let P := fun p : ℕ => if decide (cubicObstruction p)=c then (1:ℝ) else 0
  have a := observable_mean A (form ℤ) FieldOfTests all_good (weight c)
  have actual : Tendsto (fun X => A.avg X P) atTop
      (𝓝 (uniform (Aut FieldOfTests) (fun g => weight c (fieldCounts g)))) := by
    apply mean_of_change A (b:=fun p => weight c (primeCounts p)) 11 _ a
    intro p high hp
    let : Fact p.Prime := ⟨hp⟩
    have e := (local_events (p:=p) (by omega)).1
    change (if decide (cubicObstruction p)=c then _ else _)=(if cubicEvent (primeCounts p)=c then _ else _)
    rw [e]
  let w := fun b (_ : Bool) => if b=c then (1:ℝ) else 0
  have old := JointExclusion.joint_mean A w
  change Tendsto (fun X => A.avg X P) atTop (𝓝 (JointExclusion.table w)) at old
  rw [tendsto_nhds_unique actual old]
  cases c <;> norm_num [chance,w,JointExclusion.table]

private theorem section_mean (A : PrimeAverage) (c : Bool) (v : Bool → Bool → ℝ) :
    Tendsto (fun X => A.avg X (fun p =>
      (if decide (cubicObstruction p)=c then (1:ℝ) else 0) *
        v (decide (JointExclusion.quadraticObstruction p)) (decide (quarticObstruction p))))
      atTop (𝓝 (chance c*signTable v)) := by
  let V := fun xs : Test → ℕ => weight c xs * v (quadraticEvent xs) (quarticEvent xs)
  have law := observable_mean A (form ℤ) FieldOfTests all_good V
  have eval : uniform (Aut FieldOfTests) (fun g => V (fieldCounts g))=chance c*signTable v :=
    (cubic_weighted_quartic_law (cubicWeight c) v).trans
      (congrArg (fun x => x * signTable v) (cubic_marginal A c))
  change Tendsto (fun X => A.avg X (fun p => V (primeCounts p))) atTop
    (𝓝 (uniform (Aut FieldOfTests) (fun g => V (fieldCounts g)))) at law
  rw [eval] at law
  apply mean_of_change A (b:=fun p => V (primeCounts p)) 11 _ law
  intro p high hp
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hc,hq,hf⟩ := local_events (p:=p) (by omega)
  change _ = (if cubicEvent (primeCounts p)=c then (1:ℝ) else 0) *
    v (quadraticEvent (primeCounts p)) (quarticEvent (primeCounts p))
  rw [hc,hq,hf]

/-- Joint prime mean for every real statistic of the three tests, in cubic,
quadratic and quartic order. -/
theorem joint_mean (A : PrimeAverage) (v : Bool → Bool → Bool → ℝ) :
    Tendsto (fun X => A.avg X (outcomes v)) atTop (𝓝 (jointTable v)) := by
  have h := (section_mean A false (v false)).add (section_mean A true (v true))
  have total : chance false*signTable (v false)+chance true*signTable (v true)=jointTable v := by
    simp [chance,jointTable]; ring
  rw [total] at h
  apply h.congr
  intro X
  rw [←map_add]
  apply congrArg (A.avg X)
  funext p
  change _ + _ = v (decide (cubicObstruction p)) (decide (JointExclusion.quadraticObstruction p))
    (decide (quarticObstruction p))
  by_cases hc : cubicObstruction p <;> simp [hc]

theorem ordinary_law_of_pit (pit : GapDensity.DegreeOnePrimeIdealTheorem) (v : Bool → Bool → Bool → ℝ) :
    Tendsto (fun X : ℕ => (∑ p ∈ X.primesLE, outcomes v p)/X.primeCounting)
      atTop (𝓝 (jointTable v)) := by
  apply (joint_mean (GapDensity.countingAverage pit) v).congr
  intro X
  change (X.primeCounting:ℝ)⁻¹*(∑ p ∈ X.primesLE, outcomes v p)=_
  rw [div_eq_inv_mul]

private theorem indicator_density (pit : GapDensity.DegreeOnePrimeIdealTheorem)
    (P : ℕ → Prop) (v : Bool → Bool → Bool → ℝ)
    (ind : ∀ p, outcomes v p=if P p then 1 else 0) :
    Tendsto (fun X : ℕ => ((X.primesLE.filter P).card:ℝ)/X.primeCounting) atTop (𝓝 (jointTable v)) := by
  apply (ordinary_law_of_pit pit v).congr
  intro X
  simp_rw [ind]
  rw [←sum_filter]; simp

/-- Exact ordinary density of the three-test exclusion union, relative to all primes. -/
theorem union_of_pit (pit : GapDensity.DegreeOnePrimeIdealTheorem) :
    Tendsto (fun X : ℕ => ((X.primesLE.filter combinedObstruction).card:ℝ)/X.primeCounting)
      atTop (𝓝 (13/36)) := by
  let v : Bool → Bool → Bool → ℝ := fun c q k => if c || q || k then 1 else 0
  rw [←show jointTable v=13/36 by norm_num [jointTable,signTable,v]]
  apply indicator_density pit combinedObstruction v
  intro p
  by_cases hc : cubicObstruction p <;> by_cases hq : JointExclusion.quadraticObstruction p <;>
    by_cases hk : quarticObstruction p <;> simp [outcomes,v,combinedObstruction,hc,hq,hk]

/-- Primes newly excluded by the quartic test beyond both earlier tests. -/
def additionalQuartic (p : ℕ) : Prop :=
  quarticObstruction p ∧ ¬JointExclusion.unionObstruction p

theorem additional_of_pit (pit : GapDensity.DegreeOnePrimeIdealTheorem) :
    Tendsto (fun X : ℕ => ((X.primesLE.filter additionalQuartic).card:ℝ)/X.primeCounting)
      atTop (𝓝 (1/36)) := by
  let v : Bool → Bool → Bool → ℝ := fun c q k => if !c && !q && k then 1 else 0
  rw [←show jointTable v=1/36 by norm_num [jointTable,signTable,v]]
  apply indicator_density pit additionalQuartic v
  intro p
  by_cases hc : cubicObstruction p <;> by_cases hq : JointExclusion.quadraticObstruction p <;>
    by_cases hk : quarticObstruction p <;>
    simp [outcomes,v,additionalQuartic,JointExclusion.unionObstruction,hc,hq,hk]

/-- Lower relative density bound for primes missing every term of both diagonals. -/
theorem missing_of_pit (pit : GapDensity.DegreeOnePrimeIdealTheorem) {c : ℝ} (hc : c < 13/36) :
    ∀ᶠ X : ℕ in atTop, c < ((X.primesLE.filter CubicDensity.missesBoth).card:ℝ)/X.primeCounting := by
  filter_upwards [(union_of_pit pit).eventually_const_lt hc] with X h
  apply h.trans_le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (monotone_filter_right _ (fun p hp h => combined_excludes (Nat.prime_of_mem_primesLE hp) h))

#print axioms joint_mean
#print axioms ordinary_law_of_pit
#print axioms union_of_pit
#print axioms additional_of_pit
#print axioms missing_of_pit
end
end Arxiv.«2211.10788».QuarticTests
