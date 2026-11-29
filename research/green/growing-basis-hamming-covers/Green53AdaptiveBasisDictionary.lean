import Green53GrowingBasisThreshold
import Green53IndexRestrictionCount
import Green53DirectionCapTrials

/-! # Choosing the bases and their centres after a larger list is exposed -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53GrowingBasisCovers
open scoped Classical

def all_selections {n L : ℕ} (K : ℕ) (P : (Fin K → Frame n) → Prop) (b : Fin L → Frame n) : Prop :=
  ∀ f : Fin K ↪ Fin L, P (fun i => b (f i))

theorem dictionary_trials {n K L : ℕ} (P : (Fin K → Frame n) → Prop) (d e : ℕ)
    (rate : (univ.filter fun b : Fin K → Frame n => ¬P b).card*d≤Fintype.card (Fin K → Frame n))
    (room : L^K*e≤d) (pos : 0<d) :
    (univ.filter fun b : Fin L → Frame n => ¬all_selections K P b).card*e ≤ Fintype.card (Fin L → Frame n) := by
  classical
  let A := univ.filter fun b : Fin K → Frame n => ¬P b
  let B (f : Fin K ↪ Fin L) := univ.filter fun b : Fin L → Frame n => (fun i => b (f i))∈A
  let bad := univ.filter fun b : Fin L → Frame n => ¬all_selections K P b
  let all := Fintype.card (Fin L → Frame n)
  have inc : bad⊆univ.biUnion B := by
    intro b hb
    obtain ⟨f,fail⟩ := not_forall.mp (mem_filter.mp hb).2
    exact mem_biUnion.mpr ⟨f,mem_univ _,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,fail⟩⟩⟩
  have h := union_trial_bound univ B bad d all inc (fun f _ => restriction_trials f A d rate)
  have fs : Fintype.card (Fin K ↪ Fin L) ≤ L^K := by
    simpa using Fintype.card_le_of_injective (fun f : Fin K ↪ Fin L => (f : Fin K → Fin L)) DFunLike.coe_injective
  rw [card_univ] at h
  have h₁ := Nat.mul_le_mul_right e (h.trans (Nat.mul_le_mul_right all fs))
  apply Nat.le_of_mul_le_mul_left (c:=d) _ pos
  calc
    _ ≤ L^K*e*all := by simpa only [bad,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h₁
    _ ≤ _ := Nat.mul_le_mul_right all room

theorem dictionary_holes (n K L : ℕ) (large : dimension_threshold K≤n) (room : L^K*2^(n/4)≤2^(n/2)) :
    (univ.filter fun b : Fin L → Frame n => ¬all_selections K (uniform_hole (growing_scale K)) b).card *
      2^(n/4) ≤ Fintype.card (Fin L → Frame n) :=
  dictionary_trials _ _ _ (growing_holes n K large) room (by positivity)

theorem many_bases (n K : ℕ) (large : dimension_threshold K≤n) :
    let L := 2^(n/4/K)
    (univ.filter fun b : Fin L → Frame n => ¬all_selections K (uniform_hole (growing_scale K)) b).card *
      2^(n/4) ≤ Fintype.card (Fin L → Frame n) := by
  apply dictionary_holes n K _ large
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := Nat.div_mul_le_self (n/4) K; omega)

end Green53GrowingBasisCovers

#print axioms Green53GrowingBasisCovers.all_selections
#print axioms Green53GrowingBasisCovers.dictionary_trials
#print axioms Green53GrowingBasisCovers.dictionary_holes
#print axioms Green53GrowingBasisCovers.many_bases
