import PittelMarketRows

/-! # Exchangeability of the last admissible column -/

open scoped ENNReal
open Finset MeasureTheory StableMarriage
namespace Arxiv.«2406.10319».RankCollisions

noncomputable def rowLabel {n : ℕ} (x : Row n) : Option (Fin n) :=
  let S := univ.filter (fun j => x.2 j = true)
  if h : S.Nonempty then some (Classical.choose (S.exists_max_image x.1.1 h)) else none

theorem assembled_label {n : ℕ} (x : Fin n → Row n) (m : Fin n) :
    lastChoice ((assemble n x).1) ((assemble n x).2) m = rowLabel (x m) := rfl

theorem label_some {n : ℕ} (x : Row n) (a : Fin n) :
    rowLabel x = some a ↔ x.2 a = true ∧ ∀ b, x.2 b = true → x.1.1 b ≤ x.1.1 a := by
  let P : Profile n := ⟨fun _ => x.1.1,fun _ => x.1.2⟩
  let A : Admissibility n := fun e => x.2 e.2
  change lastChoice P A a = some a ↔ _
  simpa [choices,P,A] using last_spec P A a a

theorem label_none {n : ℕ} (x : Row n) : rowLabel x = none ↔ x.2 = fun _ => false := by
  classical
  dsimp only [rowLabel]
  split_ifs with h
  · obtain ⟨j,hj⟩ := h
    have hj' := (mem_filter.mp hj).2
    simp only [false_iff]
    intro e
    rw [e] at hj'
    contradiction
  · simp only [true_iff]
    funext j
    cases eq : x.2 j with
    | false => rfl
    | true => exact (h ⟨j,mem_filter.mpr ⟨mem_univ _,eq⟩⟩).elim

def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) : Row n ≃ Row n where
  toFun x := ((σ.symm.trans x.1.1,x.1.2),fun b => x.2 (σ.symm b))
  invFun x := ((σ.trans x.1.1,x.1.2),fun b => x.2 (σ b))
  left_inv := by rintro ⟨⟨u,v⟩,b⟩; simp; ext i; simp
  right_inv := by rintro ⟨⟨u,v⟩,b⟩; simp; ext i; simp

theorem relabel_label {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Row n) (a : Fin n) :
    rowLabel (relabel σ x) = some (σ a) ↔ rowLabel x = some a := by
  rw [label_some,label_some]
  simp only [relabel,Equiv.coe_fn_mk,Equiv.trans_apply,Equiv.symm_apply_apply]
  constructor
  · rintro ⟨ha,h⟩
    exact ⟨ha,fun b hb => by simpa using h (σ b) (by simpa using hb)⟩
  · rintro ⟨ha,h⟩
    exact ⟨ha,fun b hb => h _ hb⟩

theorem relabel_preserves {n : ℕ} (p : unitInterval) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (relabel σ) (rowLaw n p) (rowLaw n p) := by
  refine ⟨measurable_of_finite _,Measure.ext_of_singleton (fun x => ?_)⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have pre : (relabel σ) ⁻¹' {x} = {(relabel σ).symm x} := by
    ext y; exact (relabel σ).eq_symm_apply.symm
  rw [pre,row_atom,row_atom]
  congr 1
  exact Equiv.prod_comp σ (fun j => ProbabilityTheory.bernoulliMeasure true false p {x.2 j})

end Arxiv.«2406.10319».RankCollisions

#print axioms Arxiv.«2406.10319».RankCollisions.assembled_label
#print axioms Arxiv.«2406.10319».RankCollisions.label_some
#print axioms Arxiv.«2406.10319».RankCollisions.label_none
#print axioms Arxiv.«2406.10319».RankCollisions.relabel_label
#print axioms Arxiv.«2406.10319».RankCollisions.relabel_preserves
