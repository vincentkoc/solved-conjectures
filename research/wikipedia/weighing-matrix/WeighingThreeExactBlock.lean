import WeighingThreeIsolation

/-! Identification of each isolated submatrix with an original order-four weighing matrix. -/

set_option pp.fullNames true

namespace WeighingMatrix.ThreeStability

open Finset Matrix

variable {n : ℕ} {W : Square n} {R C : Finset (Fin n)}

theorem IsolatedBlock.original (h : IsolatedBlock W R C) (ht : Ternary W)
    (e : Fin 4 ≃ R) (f : Fin 4 ≃ C) :
    IsWeighingMatrix 3 (W.submatrix (fun i => (e i).val) (fun j => (f j).val)) := by
  refine ⟨fun i j => ht _ _,?_⟩
  ext i j
  have hi := (e i).property
  have hne (x : Fin n) (hx : x∉C) : W (e i).val x=0 := by
    by_contra hz
    exact hx (h.inside _ hi (mem_support.mpr hz))
  let F (k : Fin n) := W (e i).val k*W (e j).val k
  have hf : (∑ k,F (f k).val)=∑ k,F k := calc
    _ = ∑ k : C,F k.val := f.sum_comp (fun k => F k.val)
    _ = ∑ k∈C,F k := sum_coe_sort C F
    _ = ∑ k,F k := sum_subset (subset_univ C) (fun x _ hx => by simp [F,hne x hx])
  have he : (e i).val=(e j).val ↔ i=j := by
    rw [Subtype.coe_inj,e.injective.eq_iff]
  change (∑ k,F (f k).val)=_
  rw [hf]
  have hv := dot_of_clean (h.clean _ hi) (e j).val
  change (∑ k,F k)=_ at hv
  rw [hv]
  by_cases hij : i=j <;> simp [he,hij]

theorem pristine_original (ht : Ternary W) {r : Fin n} (hr : Pristine W r) :
    ∃ (R C : Finset (Fin n)) (e : Fin 4 ≃ R) (f : Fin 4 ≃ C),
      r∈R ∧ IsolatedBlock W R C ∧
        IsWeighingMatrix 3 (W.submatrix (fun i => (e i).val) (fun j => (f j).val)) := by
  obtain ⟨R,C,hr,h⟩ := pristine_block ht hr
  let e := (Fintype.equivFinOfCardEq (show Fintype.card R=4 by simpa using h.rows)).symm
  let f := (Fintype.equivFinOfCardEq (show Fintype.card C=4 by simpa using h.cols)).symm
  exact ⟨R,C,e,f,hr,h,h.original ht e f⟩

#print axioms WeighingMatrix.ThreeStability.IsolatedBlock.original
#print axioms WeighingMatrix.ThreeStability.pristine_original

end WeighingMatrix.ThreeStability
