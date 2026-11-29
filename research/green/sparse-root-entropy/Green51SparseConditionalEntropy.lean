import Green51SparseRootEntropyLaw

/-! # Sharp conditional logarithmic probability for sparse rows with a second root orbit -/

open scoped Pointwise

namespace Green51SparseRootEntropy
open Finset Real Filter Green51OneHoleRoots Green51BoundaryPairs Green51ExceptionalRoots Green51SparseRootExamples
open Green51HyperplaneAsymptotic
open scoped Classical Topology Pointwise

theorem one_hole_entropy {d : ℕ→ℕ} (above : Tendsto (fun n => (d n:ℝ)/Real.sqrt (2^n:ℕ)) atTop atTop)
    (sparse : Tendsto (fun n => ((2^n:ℕ):ℝ)/d n) atTop atTop) :
    Tendsto (fun n => Real.log (uniqueRows (Half n) (4*d n)).card/(4*(d n:ℝ)*sliceLog n (d n))) atTop (𝓝 1) := by
  obtain ⟨grow,logs,_,cheap,ready⟩ := sparse_input_rates above sparse
  have p : ∀ᶠ n in atTop, (0:ℝ)<4*d n := (grow.eventually_ge_atTop 1).mono (fun n h => by
    have pos : (0:ℝ)< d n := by exact_mod_cast h
    positivity)
  have ratio : Tendsto (fun n => 4*((seedIndex n:ℝ)+2)/(4*(d n:ℝ))) atTop (𝓝 0) := by
    convert cheap using 1; funext n; ring
  have z : Tendsto (fun n => (0:ℝ)/(4*(d n:ℝ))) atTop (𝓝 0) := by simp [tendsto_const_nhds]
  apply log_sandwich (fun n => 4*(d n:ℝ)) (fun n => 4*((seedIndex n:ℝ)+2)) (fun n => sliceLog n (d n))
    (fun n => Real.log (uniqueRows (Half n) (4*d n)).card) (fun _ => 0) (Real.log 8+1) p logs ratio z
  filter_upwards [ready] with n hn
  simpa only [zero_add,sliceLog] using (sparse_intervals hn.1 hn.2.1 hn.2.2).2.2

theorem sparse_root_entropies {d : ℕ→ℕ} (above : Tendsto (fun n => (d n:ℝ)/Real.sqrt (2^n:ℕ)) atTop atTop)
    (sparse : Tendsto (fun n => ((2^n:ℕ):ℝ)/d n) atTop atTop) :
    Tendsto (fun n => Real.log (attainingRows (Half n) (d n)).card/((d n:ℝ)*sliceLog n (d n))) atTop (𝓝 1) ∧
    Tendsto (fun n => Real.log (irregularRows (Half n) (4*d n)).card/((d n:ℝ)*sliceLog n (d n))) atTop (𝓝 1) := by
  have cmp (n : ℕ) := card_le_card (attaining_subset (V:=Half n) (d n))
  exact ⟨selected_entropy above sparse (Eventually.of_forall fun n => ⟨le_rfl,cmp n⟩),
    selected_entropy above sparse (Eventually.of_forall fun n => ⟨cmp n,le_rfl⟩)⟩

theorem conditional_entropy {d : ℕ→ℕ} (above : Tendsto (fun n => (d n:ℝ)/Real.sqrt (2^n:ℕ)) atTop atTop)
    (sparse : Tendsto (fun n => ((2^n:ℕ):ℝ)/d n) atTop atTop) :
    Tendsto (fun n => Real.log (((irregularRows (Half n) (4*d n)).card:ℝ)/(uniqueRows (Half n) (4*d n)).card)/
      (4*(d n:ℝ)*sliceLog n (d n))) atTop (𝓝 (-(3/4:ℝ))) := by
  have num := (sparse_root_entropies above sparse).2
  have den := one_hole_entropy above sparse
  have both := (num.const_mul (1/4:ℝ)).sub den
  norm_num at both
  apply both.congr'
  filter_upwards [(sparse_input_rates above sparse).2.2.2.2] with n h
  have p := (sparse_intervals h.1 h.2.1 h.2.2).1
  rw [Real.log_div (by exact_mod_cast p.2.1.ne') (by exact_mod_cast p.2.2.ne')]
  ring

end Green51SparseRootEntropy

#print axioms Green51SparseRootEntropy.one_hole_entropy
#print axioms Green51SparseRootEntropy.sparse_root_entropies
#print axioms Green51SparseRootEntropy.conditional_entropy
