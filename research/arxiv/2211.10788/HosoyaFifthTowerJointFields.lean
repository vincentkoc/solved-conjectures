import HosoyaFifthTowerOldStatistics
import HosoyaQuinticRealMarginal

/-! Put the higher fifth-power models and the earlier seven polynomials in
one finite normal field at each level. -/
namespace Arxiv.«2211.10788».FifthTowerJoint
open Polynomial Finset Erdos478 Erdos478.FrobeniusCounts Erdos478.CollisionLaw
open DicksonModels
open scoped Classical
noncomputable section

private def models (e : ℕ) : Finset ℚ[X] :=
  univ.image (FifthTower.family ℚ e) ∪ univ.image (QuarticTests.form ℚ)
def jointPoly (e : ℕ) := ∏ P ∈ (models e).erase 0, P
abbrev FieldOf (e : ℕ) := (jointPoly e).SplittingField
private theorem split {e : ℕ} {P : ℚ[X]} (mem : P∈models e) :
    (P.map (algebraMap ℚ (FieldOf e))).Splits := by
  by_cases z : P=0
  · simp [z]
  have nz : jointPoly e≠0 := prod_ne_zero_iff.mpr (fun Q h => (mem_erase.mp h).1)
  have div : P∣jointPoly e := dvd_prod_of_mem id (mem_erase.mpr ⟨z,mem⟩)
  exact (SplittingField.splits (jointPoly e)).of_dvd
    (Polynomial.map_ne_zero nz) (Polynomial.map_dvd _ div)

theorem tower_splits (e : ℕ) (i : Fin 8) : (FifthTower.family (FieldOf e) e i).Splits := by
  have mem : FifthTower.family ℚ e i ∈ models e := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have h := split mem
  fin_cases i <;> simpa [FifthTower.family,FifthTower.toricPoly,QuinticTests.level,model_map,
    map_cyclotomic,Polynomial.map_ofNat,_root_.map_ofNat] using h

theorem previous_splits (e : ℕ) (i : QuarticTests.Test) : (QuarticTests.form (FieldOf e) i).Splits := by
  rw [←QuarticTests.form_map (algebraMap ℚ (FieldOf e))]
  exact split (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))

abbrev Index := QuarticTests.Test ⊕ FifthTower.Test

def jointForm (R : Type*) [CommRing R] (e : ℕ) : Index → R[X] :=
  Sum.elim (QuarticTests.form R) (FifthTower.form R e)

theorem previous_good (e : ℕ) (i : QuarticTests.Test) :
    Good (QuarticTests.form ℤ i) ∧ ((QuarticTests.form ℤ i).map (Int.castRingHom (FieldOf e))).Splits := by
  open QuarticTests in
    refine ⟨⟨form_monic _ _,?_,?_⟩,?_⟩
    · rw [form_degree]; cases i <;> decide
    · rw [form_map]; exact form_separable _ _ (rational_regular i)
    · rw [form_map]; exact previous_splits e i

theorem joint_good (e : ℕ) (i : Index) :
    Good (jointForm ℤ e i) ∧ ((jointForm ℤ e i).map (Int.castRingHom (FieldOf e))).Splits := by
  cases i with
  | inl j => exact previous_good e j
  | inr j =>
    refine ⟨(FifthTower.good e j).1,?_⟩
    change ((FifthTower.form ℤ e j).map _).Splits
    cases j with
    | cyclo => rw [FifthTower.form,map_cyclotomic]; exact tower_splits e 0
    | source => rw [FifthTower.form,model_map]; exact tower_splits e 5
    | target => rw [FifthTower.form,model_map]; exact tower_splits e 6
    | previous => rw [FifthTower.form,model_map]; exact tower_splits e 7

#print axioms joint_good
end
end Arxiv.«2211.10788».FifthTowerJoint
