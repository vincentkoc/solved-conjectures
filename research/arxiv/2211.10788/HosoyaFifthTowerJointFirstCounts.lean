import HosoyaFifthTowerJointFields
import HosoyaFifthTowerDensity

/-! Joint prime counts for a first failure after passing the earlier divisor tests. -/
namespace Arxiv.«2211.10788».FifthTowerJoint
open Polynomial Finset Filter Topology Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open Erdos478.CollisionLaw hiding Test
open QuarticTests QuinticJointLaw DicksonModels PrimaryObstructions
open scoped Classical
noncomputable section

def fresh (e p : ℕ) := FifthTower.firstFailure e p ∧ ¬combinedObstruction p

def freshMass (e : ℕ) : ℝ := (11/450)*(1/125)^e

private def cell (v : Index → ℕ) : ℝ :=
  clear (fun i => v (.inl i)) * FifthTower.weight (fun i => v (.inr i))

private theorem local_cell {p : ℕ} [Fact p.Prime] (hp : 11<p) (e : ℕ) :
    cell (fun i => primeRoots (jointForm ℤ e i) p)=if fresh e p then 1 else 0 := by
  obtain ⟨c,q,k⟩ := local_events (by omega : p≠11)
  change clear (primeCounts p)*FifthTower.weight (fun i => primeRoots (FifthTower.form ℤ e i) p)=_
  rw [←FifthTower.prime_weight hp e]
  simp only [clear,c,q,k,fresh,combinedObstruction,Bool.or_eq_true,decide_eq_true_eq]
  split_ifs <;> simp_all

theorem fresh_mean (A : PrimeAverage) (e : ℕ) :
    Tendsto (fun X => A.avg X (fun p => if fresh e p then (1:ℝ) else 0))
      atTop (𝓝 (freshMass e)) := by
  let : NumberField (FieldOf e) := ⟨⟩
  let : Normal ℚ (FieldOf e) := SplittingField.instNormal _
  let : IsGalois ℚ (FieldOf e) := {to_isSeparable:=inferInstance,to_normal:=inferInstance}
  let L := Classical.choice (FifthTower.layer_of_splits e (tower_splits e))
  have sp (b : Bool) : (model (FieldOf e) 5 b).Splits := by
    cases b
    · exact tower_splits e 3
    · exact tower_splits e 4
  have realLaw := observable_mean A (form ℤ) (FieldOf e) (previous_good e) realClear
  have actual := tendsto_nhds_unique realLaw (real_clear_mean A)
  change (∑ g : Aut (FieldOf e),realClear (earlier g))/(Fintype.card (Aut (FieldOf e)):ℝ)=11/36 at actual
  have law := old_layer_sum L sp (previous_splits e) clear
  change 25*(125:ℝ)^e*(∑ g : Aut (FieldOf e), clear (earlier g)*lawAt e g)=
    2*(∑ g : Aut (FieldOf e),realClear (earlier g)) at law
  have value : uniform (Aut (FieldOf e)) (fun g => cell (fun i => fixed (FieldOf e) (jointForm ℤ e i) g))=
      freshMass e := by
    change (∑ g : Aut (FieldOf e),clear (earlier g)*lawAt e g)/(Fintype.card (Aut (FieldOf e)):ℝ)=_
    have nz : (Fintype.card (Aut (FieldOf e)):ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    unfold freshMass
    rw [one_div,inv_pow]
    field_simp [nz] at actual ⊢
    linarith only [law,actual]
  rw [←value]
  apply mean_of_change A (b:=fun p => cell (fun i => primeRoots (jointForm ℤ e i) p)) 11
    (fun p hp pr => by let : Fact p.Prime := ⟨pr⟩; exact (local_cell hp e).symm)
    (observable_mean A (jointForm ℤ e) (FieldOf e) (joint_good e) cell)

#print axioms fresh_mean
end
end Arxiv.«2211.10788».FifthTowerJoint
