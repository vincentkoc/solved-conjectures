import WeighingThreeDamage
import WeighingThreeExactBlock

/-! Quantitative coverage by isolated order-four weighing matrices. -/

set_option pp.fullNames true

namespace WeighingMatrix.ThreeStability

open Finset

variable {n : ℕ} (W : Square n)

/-- Indices on the opposite side incident to at least one index in `S`. -/
def incident (S : Finset (Fin n)) : Finset (Fin n) := S.biUnion (support W)

theorem incident_count (S : Finset (Fin n)) :
    ((incident W S).card:ℤ) ≤ ∑ i∈S,((support W i).card:ℤ) := by
  exact_mod_cast card_biUnion_le

theorem incident_damage (ht : Ternary W) :
    ((incident W (damaged W)).card:ℤ) ≤ 4*energy W :=
  (incident_count W _).trans (damaged_support W ht)

/-- Clean columns incident to a damaged row. -/
def boundaryCols := incident W (damaged W) \ damaged W.transpose

theorem boundary_rows (ht : Ternary W) :
    ((incident W.transpose (boundaryCols W)).card:ℤ) ≤ 12*energy W := by
  have h (c) (hc : c∈boundaryCols W) : (support W.transpose c).card=3 :=
    clean_card (ternary_transpose ht) (by
      by_contra hn
      exact (mem_sdiff.mp hc).2 ((damaged_iff W.transpose).mpr hn))
  calc
    _ ≤ ∑ c∈boundaryCols W,((support W.transpose c).card:ℤ) := incident_count _ _
    _ = 3*((boundaryCols W).card:ℤ) := by
      rw [sum_congr rfl (g:=fun _ => (3:ℤ)) (fun c hc => by exact_mod_cast h c hc)]
      simp [mul_comm]
    _ ≤ 3*((incident W (damaged W)).card:ℤ) := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card (sdiff_subset (s:=incident W (damaged W)) (t:=damaged W.transpose))) (by norm_num)
    _ ≤ _ := by linarith [incident_damage W ht]

def exceptionalRows := damaged W ∪ incident W.transpose (damaged W.transpose) ∪
    incident W.transpose (boundaryCols W)

theorem pristine_of_outside {r : Fin n} (hr : r∉exceptionalRows W) : Pristine W r := by
  simp only [exceptionalRows,mem_union,not_or] at hr
  refine ⟨by simpa [damaged_iff] using hr.1.1,?_,?_⟩
  · intro c hc
    by_contra hn
    exact hr.1.2 (mem_biUnion.mpr ⟨c,(damaged_iff W.transpose).mpr hn,row_col.mpr hc⟩)
  · intro c hc u hu
    by_contra hn
    have hd : c∉damaged W.transpose := by
      intro h
      exact hr.1.2 (mem_biUnion.mpr ⟨c,h,row_col.mpr hc⟩)
    have hb : c∈boundaryCols W :=
      mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u,(damaged_iff W).mpr hn,row_col.mp hu⟩,hd⟩
    exact hr.2 (mem_biUnion.mpr ⟨c,hb,row_col.mpr hc⟩)

theorem exceptional_count (ht : Ternary W) :
    ((exceptionalRows W).card:ℤ)≤17*energy W := by
  have h₁ := card_union_le (damaged W) (incident W.transpose (damaged W.transpose))
  have h₂ := card_union_le (damaged W ∪ incident W.transpose (damaged W.transpose))
      (incident W.transpose (boundaryCols W))
  have h₃ := incident_damage W.transpose (ternary_transpose ht)
  rw [energy_transpose] at h₃
  unfold exceptionalRows
  linarith [damaged_count W,boundary_rows W ht]

theorem isolated_stability (ht : Ternary W) :
    ∃ S : Finset (Fin n), (S.card:ℤ)≤17*energy W ∧ ∀ r∉S,
      ∃ (R C : Finset (Fin n)) (e : Fin 4 ≃ R) (f : Fin 4 ≃ C), r∈R ∧
        IsolatedBlock W R C ∧ IsWeighingMatrix 3 (W.submatrix (fun i => (e i).val) (fun j => (f j).val)) :=
  ⟨exceptionalRows W,exceptional_count W ht,fun _ hr => pristine_original ht (pristine_of_outside W hr)⟩

#print axioms WeighingMatrix.ThreeStability.exceptional_count
#print axioms WeighingMatrix.ThreeStability.isolated_stability

end WeighingMatrix.ThreeStability
