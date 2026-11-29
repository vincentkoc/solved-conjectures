import Green53QuotientPairOverlap
import Green53WeightedSecondMoment
import Green53IndependentArrayTests

/-! # Joint label membership on a pair of quotient graphs -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianQuotientThreshold
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2
variable {W : Type*} [Fintype W] [AddCommGroup W] [Module F W]

noncomputable def overlap_count (S : Finset W) (h : W) := (univ.filter fun x => x∈S ∧ x+h∈S).card
noncomputable def overlap_energy (S : Finset W) (H : Submodule F W) : ℝ :=
  (∑ h : H,(overlap_count S h.val:ℝ))/((Fintype.card W:ℝ)*Fintype.card H)

theorem section_energy (S : Finset W) (H : Submodule F W) :
    mass (fun z : W×H => z.1∈S ∧ z.1+z.2.val∈S)=overlap_energy S H := by
  rw [←avg_indicator]
  unfold avg overlap_energy
  rw [Fintype.sum_prod_type,sum_comm,Fintype.card_prod,Nat.cast_mul]
  congr 1
  apply sum_congr rfl
  intro h _
  calc
    _ = ∑ x : W, if x∈S ∧ x+h.val∈S then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases p : x∈S ∧ x+h.val∈S <;> simp [p]
    _ = _ := by simp [overlap_count,sum_boole]

theorem mask_column {l : ℕ} (f g : Fin l→W) (S : Finset W) :
    mass (fun z => channel f z∈S ∧ channel g z∈S)=overlap_energy S (offset f g).range := by
  classical
  let H := (offset f g).range
  let A (h : H) := univ.filter fun x : W => x∈S ∧ x+h.val∈S
  let P (z : W×H) := z.1∈S ∧ z.1+z.2.val∈S
  have same (z : W×Cube l) : (channel f z∈S ∧ channel g z∈S) ↔ P (shared_channel f g z) := by
    have id : channel g z=channel f z+offset f g z.2 := by simp [channel_apply,offset]
    change (channel f z∈S ∧ channel g z∈S) ↔ channel f z∈S ∧ channel f z+offset f g z.2∈S
    rw [id]
  rw [mass_ext same,linear_pull (shared_channel f g) (shared_onto f g) P]
  exact (mass_instances _ _ (fun _ => Iff.rfl)).trans (section_energy S H)

theorem variable_trials {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] (P : I→Ω→Prop) :
    mass (fun w : I→Ω => ∀ i,P i (w i))=∏ i,mass (P i) := by
  classical
  let U (i : I) := univ.filter (P i)
  rw [mass_finset _ (Fintype.piFinset U) (by intro w; simp [Fintype.mem_piFinset,U])]
  simp only [Fintype.card_piFinset,Nat.cast_prod,Fintype.card_pi,←prod_div_distrib,mass,U]

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.overlap_count
#print axioms Green53CriticalPairCodimension.overlap_energy
#print axioms Green53CriticalPairCodimension.section_energy
#print axioms Green53CriticalPairCodimension.mask_column
#print axioms Green53CriticalPairCodimension.variable_trials
