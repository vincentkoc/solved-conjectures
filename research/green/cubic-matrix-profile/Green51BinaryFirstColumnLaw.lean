import Green51BinaryColumnElimination

/-! # splitting a uniform linear span according to its first column -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51CubicMatrixProfile

variable {W : Type*} [AddCommGroup W] [Module F W] [Fintype W]

noncomputable def columnRate (d : ℕ) (y : W) : ℝ :=
  ((univ.filter fun a : Fin d → W => y∉Submodule.span F (Set.range a)).card:ℝ)/(Fintype.card W:ℝ)^d

noncomputable def sliceRate (d : ℕ) (y b : W) : ℝ :=
  ((univ.filter fun a : Fin d → W => y∉Submodule.span F (insert b (Set.range a))).card:ℝ)/(Fintype.card W:ℝ)^d

theorem split_first (d : ℕ) (y : W) :
    columnRate (d+1) y * Fintype.card W = ∑ b : W,sliceRate d y b := by
  have counts : (univ.filter fun a : Fin (d+1) → W => y∉Submodule.span F (Set.range a)).card =
      ∑ b : W,(univ.filter fun a : Fin d → W => y∉Submodule.span F (insert b (Set.range a))).card := by
    let g (a : Fin (d+1) → W) : ℕ := if y∉Submodule.span F (Set.range a) then 1 else 0
    rw [card_filter]
    change (∑ a,g a)=_
    rw [←(Fin.consEquiv (fun _ : Fin (d+1) => W)).sum_comp g,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro b _
    rw [card_filter]
    apply sum_congr rfl
    intro a _
    change (if y∉Submodule.span F (Set.range (Fin.cons b a)) then 1 else 0)=_
    rw [Fin.range_cons]
  have pos : (Fintype.card W:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold columnRate sliceRate
  rw [counts,Nat.cast_sum,←Finset.sum_div,pow_succ]
  field_simp

theorem slice_zero (d : ℕ) (y : W) : sliceRate d y 0 = columnRate d y := by
  simp only [sliceRate,columnRate,Submodule.span_insert_zero]

theorem slice_target (d : ℕ) (y : W) : sliceRate d y y=0 := by
  have all (a : Fin d → W) : y∈Submodule.span F (insert y (Set.range a)) :=
    Submodule.subset_span (Set.mem_insert y _)
  simp [sliceRate,all]

theorem slice_quotient (d : ℕ) (y b : W)
    (V := Submodule.span F ({b} : Set W)) (hv : V=Submodule.span F ({b} : Set W) := by rfl)
    [Fintype (W ⧸ V)] : sliceRate d y b=columnRate d (V.mkQ y) := by
  subst V
  let V := Submodule.span F ({b} : Set W)
  let T := univ.filter (fun a : Fin d → (W ⧸ V) => V.mkQ y∉Submodule.span F (Set.range a))
  have eq : univ.filter (fun a : Fin d → W => y∉Submodule.span F (insert b (Set.range a))) =
      univ.filter (fun a : Fin d → W => (fun i => V.mkQ (a i))∈T) := by
    ext a
    simp only [T,mem_filter,mem_univ,true_and]
    change (y∉Submodule.span F (insert b (Set.range a))) ↔
        V.mkQ y∉Submodule.span F (Set.range (V.mkQ ∘ a))
    rw [Set.range_comp]
    exact not_congr (quotient_column b y _)
  have cross := column_uniform V T
  unfold sliceRate columnRate
  rw [eq]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  push_cast
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin] at cross
  exact_mod_cast cross

theorem empty_columns (y : W) (ny : y ≠ 0) : columnRate 0 y=1 := by
  simp [columnRate,ny]

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.columnRate
#print axioms Green51CubicMatrixProfile.sliceRate
#print axioms Green51CubicMatrixProfile.split_first
#print axioms Green51CubicMatrixProfile.slice_zero
#print axioms Green51CubicMatrixProfile.slice_target
#print axioms Green51CubicMatrixProfile.slice_quotient
#print axioms Green51CubicMatrixProfile.empty_columns
