import Erdos478SharpSignCeilings
import Erdos478ArithmeticSignMeans

/-! A total fixed-point count reaches its largest admissible value only
when each coordinate reaches its own largest value in its sign class. -/
namespace Erdos478.ScalarPeaks
open Finset Equiv FrobeniusCounts ParityResolved LowGapAction DiscriminantCharacters JacobiClasses
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] (k : I → ℕ)

def rowMass (s : I → ℤˣ) : ℝ := ∏ i,extremeWeight (k i) (s i)

theorem top_in_row (two : ∀ i,2≤k i) (s : I → ℤˣ) {h : ℕ} (hs : h≤oddCoordinates s)
    (π : signRows (fun i ↦ Fin (k i)) s) :
    (∑ i,pointCount (π i).val)+2*h=∑ i,k i ↔
      oddCoordinates s=h ∧ ∀ i,pointCount (π i).val=extremeCount (k i) (s i) := by
  have bound (i : I) : pointCount (π i).val≤extremeCount (k i) (s i) :=
    (count_le_extreme (π i).val).trans_eq (congrArg (extremeCount (k i)) (π i).prop)
  have sum := sum_le_sum (s:=(univ : Finset I)) (fun i _ ↦ bound i)
  have ex := extreme_sum k two s
  constructor
  · intro hit
    refine ⟨by omega,?_⟩
    have eq : (∑ i,pointCount (π i).val)=∑ i,extremeCount (k i) (s i) := by omega
    exact fun i ↦ (sum_eq_sum_iff_of_le (fun j _ ↦ bound j)).mp eq i (mem_univ i)
  · rintro ⟨rfl,hm⟩
    simpa only [hm] using ex

theorem row_top_mass (two : ∀ i,2≤k i) (s : I → ℤˣ) {h : ℕ} (hs : h≤oddCoordinates s) :
    uniform (signRows (fun i ↦ Fin (k i)) s) (fun π ↦
      if (∑ i,pointCount (π i).val)+2*h=∑ i,k i then 1 else 0)=
      if oddCoordinates s=h then rowMass k s else 0 := by
  by_cases eq : oddCoordinates s=h
  · rw [if_pos eq]
    have cv (π : signRows (fun i ↦ Fin (k i)) s) :
        (if (∑ i,pointCount (π i).val)+2*h=∑ i,k i then (1:ℝ) else 0)=
          ∏ i,if pointCount (π i).val=extremeCount (k i) (s i) then 1 else 0 := by
      trans if ∀ i,pointCount (π i).val=extremeCount (k i) (s i) then 1 else 0
      · by_cases hm : ∀ i,pointCount (π i).val=extremeCount (k i) (s i)
        · rw [if_pos hm,if_pos ((top_in_row k two s hs π).mpr ⟨eq,hm⟩)]
        · rw [if_neg hm,if_neg (fun a ↦ hm ((top_in_row k two s hs π).mp a).2)]
      · convert! all_indicator (fun i ↦ pointCount (π i).val=extremeCount (k i) (s i)) using 1 <;> congr!
    simp_rw [cv]
    apply Eq.trans (uniform_pi (fun i ↦ {π : Perm (Fin (k i)) // Perm.sign π=s i})
      (fun i π ↦ if pointCount π.val=extremeCount (k i) (s i) then (1:ℝ) else 0))
    apply prod_congr rfl
    intro i _
    have fit : extremeCount (k i) (s i)≤k i := by unfold extremeCount; split <;> omega
    exact (sign_atom _ _ _ (two i) fit).trans ((extreme_atom _ (two i) (s i) (s i)).trans (if_pos rfl))
  · have hn (π : signRows (fun i ↦ Fin (k i)) s) :
        ¬(∑ i,pointCount (π i).val)+2*h=∑ i,k i := fun yes ↦ eq ((top_in_row k two s hs π).mp yes).1
    simp only [if_neg eq,if_neg (hn _)]
    simp [uniform]

#print axioms rowMass
#print axioms top_in_row
#print axioms row_top_mass
end
end Erdos478.ScalarPeaks
