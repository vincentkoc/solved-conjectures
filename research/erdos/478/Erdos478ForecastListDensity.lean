import Erdos478ForecastListProduct
import Erdos478UniformGapForecasts

/-! # Ordinary prime frequencies of perfect factorial-gap forecast lists -/

namespace Erdos478.CollisionPatterns
open Finset Polynomial FrobeniusCounts FirstCollision BinaryGap GapDensity GapSieve SplittingDensity
open Filter Topology
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

def covered (P : ι → Forecast) (s : Finset ℕ) (p : ℕ) : Prop := ∃ i, primeErrors s (P i) p=0

def listLaw (J : ℕ) (P : ι → Forecast) (s : Finset ℕ) : ℝ :=
  density (Icc 2 J) (fun a => ∃ i, errors s (P i) (extend (Icc 2 J) a)=0)

omit [Fintype ι] in
theorem menu_limit (pit : DegreeOnePrimeIdealTheorem) {J : ℕ} (P : ι → Forecast) {s : Finset ℕ}
    (inside : ∀ l∈s, 2≤l ∧ l≤J) :
    Tendsto (fun X => fraction X (covered P s)) atTop (𝓝 (listLaw J P s)) := by
  apply density_limit pit _ (fun _ h => (mem_Icc.mp h).1) _ _ 0
  intro p _ _
  apply exists_congr
  intro i
  rw [errors_extend (P i) (fun k => (endpoints k p).card) inside]
  rfl

theorem model_listLaw {J : ℕ} (P : ι → Forecast) {s : Finset ℕ}
    (inside : ∀ l∈s, 2≤l ∧ l≤J) :
    listLaw J P s=successMass (FieldOf (Icc 2 J)) P s := by
  apply congrArg (uniform _)
  funext g
  let x := counts (FieldOf (Icc 2 J)) g
  change (@ite ℝ (∃ i, errors s (P i) (extend (Icc 2 J) (fun j => x j.val))=0)
    (Classical.propDecidable _) 1 0)=live (surviving P s x).card
  have eq (i) := errors_extend (P i) x inside
  simp_rw [eq]
  by_cases yes : ∃ i, errors s (P i) x=0
  · obtain ⟨i,hi⟩ := yes
    have ne : (surviving P s x).Nonempty := ⟨i,by simp [surviving,hi]⟩
    simp [show ∃ i, errors s (P i) x=0 from ⟨i,hi⟩,live,ne.card_pos.ne']
  · have emp : surviving P s x=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i
      simpa only [surviving,mem_filter,mem_univ,true_and] using (show ¬errors s (P i) x=0 from fun h => yes ⟨i,h⟩)
    simp [yes,emp,live]

/-- The term charging split answers is bounded by the number of available
indices beyond the first, divided by the shortest allowed length. -/
theorem list_law_bound {J H : ℕ} (hH : 0<H) (P : ι → Forecast) {s : Finset ℕ}
    (good : ∀ l∈s, l.Prime ∧ broad l ∧ 3<l ∧ H≤l ∧ l≤J) :
    listLaw J P s ≤ (∏ l∈s, (1-(l:ℝ)⁻¹))+((Fintype.card ι-1:ℕ):ℝ)/H := by
  let K := FieldOf (Icc 2 J)
  let : Normal ℚ K := SplittingField.instNormal _
  have inside (l) (h : l∈s) := And.intro (good l h).1.two_le (good l h).2.2.2.2
  rw [model_listLaw P inside]
  have bd := list_product K P s hH (fun l h => by obtain ⟨a,b,c,d,_⟩ := good l h; exact ⟨a,b,c,d⟩)
    (fun l h i hi hil => gap_splits (fun k hk => by have := (mem_Icc.mp hk).1; omega)
      (mem_Icc.mpr ⟨hi,hil.trans (inside l h).2⟩))
  apply bd.trans
  refine add_le_add le_rfl ?_
  rw [excess_eq,← div_eq_inv_mul]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg H)
  exact sub_le_self _ (uniform_nonneg (fun _ => excess_nonneg _))

#print axioms menu_limit
#print axioms model_listLaw
#print axioms list_law_bound
end
end Erdos478.CollisionPatterns
