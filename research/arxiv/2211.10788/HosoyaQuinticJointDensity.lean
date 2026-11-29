import HosoyaQuinticRealMarginal
import HosoyaQuinticAdditionalDensity

/-! Compute the overlap between the quintic divisor test and its predecessors. -/
namespace Arxiv.«2211.10788».QuinticJointLaw
open Finset Polynomial Filter Topology Erdos478 Erdos478.FrobeniusCounts
open Erdos478.RootMoments
open Erdos478.CollisionLaw hiding Test
open QuarticTests QuinticTests DicksonModels PrimaryObstructions
open scoped Classical
noncomputable section

private def product := commonPoly*productPoly
private abbrev L := product.SplittingField
local instance : NumberField L := ⟨⟩
local instance : Normal ℚ L := SplittingField.instNormal product
local instance : IsGalois ℚ L :=
  { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal _ }

private theorem splits_factor {P : ℚ[X]} (dvd : P ∣ product) :
    (P.map (algebraMap ℚ L)).Splits := by
  have a : commonPoly.Monic := monic_prod_of_monic _ _ (fun i _ => family_monic ℚ i)
  have b : productPoly.Monic := monic_prod_of_monic _ _ (fun i _ => form_monic ℚ i)
  have mon : product.Monic := a.mul b
  exact (SplittingField.splits product).of_dvd (mon.map (algebraMap ℚ L)).ne_zero
    (Polynomial.map_dvd (algebraMap ℚ L) dvd)

private theorem old_splits (i : Test) : (form L i).Splits := by
  rw [←form_map (algebraMap ℚ L)]
  exact splits_factor ((dvd_prod_of_mem (form ℚ) (mem_univ i)).trans (dvd_mul_left ..))

private theorem new_splits (i : Fin 5) : (family L i).Splits := by
  rw [←family_map (algebraMap ℚ L)]
  exact splits_factor ((dvd_prod_of_mem (family ℚ) (mem_univ i)).trans (dvd_mul_right ..))

private theorem models (b : Bool) : (model L 5 b).Splits := by
  cases b
  · exact new_splits 3
  · exact new_splits 4

private theorem old_good (i : Test) :
    Good (form ℤ i) ∧ ((form ℤ i).map (Int.castRingHom L)).Splits := by
  refine ⟨⟨form_monic _ _,?_,?_⟩,?_⟩
  · rw [form_degree]; cases i <;> decide
  · rw [form_map]; exact form_separable _ _ (rational_regular i)
  · rw [form_map]; exact old_splits i

private theorem all_good (i : Joint.Index) :
    Good (Joint.form ℤ i) ∧ ((Joint.form ℤ i).map (Int.castRingHom L)).Splits := by
  cases i with
  | inl j => exact old_good j
  | inr b =>
    have good := (model_good b).1
    refine ⟨good,?_⟩
    change ((model ℤ 5 b).map (Int.castRingHom L)).Splits
    rw [model_map]; exact models b

private def cell (v : Joint.Index → ℕ) : ℝ :=
  clear (fun i => v (.inl i)) * weight (fun b => v (.inr b))

private theorem local_cell {p : ℕ} [Fact p.Prime] (ne : p≠11) :
    cell (fun i => primeRoots (Joint.form ℤ i) p)=if Joint.additional p then 1 else 0 := by
  have ⟨c,q,k⟩ := local_events ne
  have hs := model_roots (p:=p) (n:=5) (by decide) ne false
  have ht := model_roots (p:=p) (n:=5) (by decide) ne true
  simp only [if_true,if_false,Bool.false_eq_true] at hs ht
  have z : primeRoots (model ℤ 5 true) p=0 ↔ ¬∃ x : ZMod p, 11*DicksonDivisors.D 5 x=27 := by
    simpa only [not_lt,Nat.le_zero] using not_congr ht
  change (if cubicEvent (primeCounts p) || quadraticEvent (primeCounts p) || quarticEvent (primeCounts p)
    then (0:ℝ) else 1)*(if 0<primeRoots (model ℤ 5 false) p ∧ primeRoots (model ℤ 5 true) p=0 then 1 else 0)=_
  simp only [c,q,k,hs,z,Joint.additional,fails,combinedObstruction,Bool.or_eq_true,decide_eq_true_eq,or_assoc]
  by_cases d : combinedObstruction p <;> by_cases e : fails 5 p <;>
    simp only [combinedObstruction,fails] at d e <;> simp [d,e]

/-- The quintic test excludes an additional 11/450 of all primes beyond the three earlier tests. -/
theorem extra_mean (A : PrimeAverage) :
    Tendsto (fun X => A.avg X (fun p => if Joint.additional p then (1:ℝ) else 0))
      atTop (𝓝 (11/450)) := by
  let r := Classical.choice (data_of_family_splits new_splits)
  have realLaw := observable_mean A (form ℤ) L old_good realClear
  have realMean := tendsto_nhds_unique realLaw (real_clear_mean A)
  change (∑ g : Aut L, realClear (earlier g))/(Fintype.card (Aut L):ℝ)=11/36 at realMean
  have sumRule := relative_quintic_sum r models old_splits clear
  change 25*(∑ g : Aut L, clear (earlier g)*quintic g)=2*(∑ g : Aut L, realClear (earlier g)) at sumRule
  have h : uniform (Aut L) (fun g => cell (fun i => fixed L (Joint.form ℤ i) g))=11/450 := by
    change (∑ g : Aut L, clear (earlier g)*quintic g)/(Fintype.card (Aut L):ℝ)=11/450
    have nz : (Fintype.card (Aut L):ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [nz] at realMean ⊢
    linarith
  rw [←h]
  apply mean_of_change A (b:=fun p => cell (fun i => primeRoots (Joint.form ℤ i) p)) 11
    (fun p high hp => by let : Fact p.Prime := ⟨hp⟩; exact (local_cell (by omega)).symm)
    (observable_mean A (Joint.form ℤ) L all_good cell)


theorem additional_of_pit (pit : GapDensity.DegreeOnePrimeIdealTheorem) :
    Tendsto (fun X : ℕ => ((X.primesLE.filter Joint.additional).card:ℝ)/X.primeCounting)
      atTop (𝓝 (11/450)) := by
  apply (extra_mean (GapDensity.countingAverage pit)).congr
  intro X
  change (X.primeCounting:ℝ)⁻¹*(∑ p ∈ X.primesLE, if Joint.additional p then (1:ℝ) else 0)=_
  rw [←sum_filter,div_eq_inv_mul]; simp

theorem additional_constant_of_pit (pit : GapDensity.DegreeOnePrimeIdealTheorem) :
    Joint.density=11/450 := tendsto_nhds_unique (Joint.additional_of_pit pit) (additional_of_pit pit)

theorem combined_of_pit (pit : GapDensity.DegreeOnePrimeIdealTheorem) :
    Tendsto (fun X : ℕ => ((X.primesLE.filter Joint.combined).card:ℝ)/X.primeCounting)
      atTop (𝓝 (347/900)) := by
  have law := Joint.combined_of_pit pit
  rwa [additional_constant_of_pit pit,show (13/36:ℝ)+11/450=347/900 by norm_num] at law

#print axioms additional_of_pit
#print axioms additional_constant_of_pit
#print axioms combined_of_pit

#print axioms extra_mean
end
end Arxiv.«2211.10788».QuinticJointLaw
