import Green51SparseEntropyIntervals
import Green51SparseParameters

/-! # The entropy of sparse one-hole rows with two distinct root sizes -/

open scoped Pointwise

namespace Green51SparseRootEntropy
open Finset Real Filter Green51OneHoleRoots Green51BoundaryPairs Green51ExceptionalRoots Green51SparseRootExamples
open Green51HyperplaneAsymptotic Green51RootScarcity
open scoped Classical Topology Pointwise

noncomputable def sliceLog (n d : ℕ) := Real.log ((2^n:ℕ)/(d:ℝ))

theorem sparse_input_rates {d : ℕ→ℕ}
    (above : Tendsto (fun n => (d n:ℝ)/Real.sqrt (2^n:ℕ)) atTop atTop)
    (sparse : Tendsto (fun n => ((2^n:ℕ):ℝ)/d n) atTop atTop) :
    Tendsto d atTop atTop ∧ Tendsto (fun n => sliceLog n (d n)) atTop atTop ∧
      Tendsto (fun n => (seedIndex n:ℝ)/d n) atTop (𝓝 0) ∧
      Tendsto (fun n => ((seedIndex n:ℝ)+2)/d n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 10≤ n ∧ 4*d n≤2^n ∧ seedIndex n+2< d n := by
  obtain ⟨grow,cheap,logs,room⟩ := sparse_parameters (fun n => 2^n) d (fun n => by positivity) above sparse
  have cost := natural_seed_rate (s:=seedIndex) (m:=fun n => 2^n) (d:=d)
    ((eventually_ge_atTop 10).mono (fun _ h => (seed_facts h).1)) cheap
  have realgrow : Tendsto (fun n => (d n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have two : Tendsto (fun n => (2:ℝ)/d n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop realgrow
  have add : Tendsto (fun n => ((seedIndex n:ℝ)+2)/d n) atTop (𝓝 0) := by
    simpa only [add_div,zero_add] using cost.add two
  refine ⟨grow,logs,cost,add,?_⟩
  filter_upwards [eventually_ge_atTop 10,room,add.eventually_lt_const (by norm_num : (0:ℝ)<1),
    grow.eventually_ge_atTop 1] with n hn h4 h p
  have rd : (0:ℝ)< d n := by exact_mod_cast p
  have t := (div_lt_iff₀ rd).mp h
  simp only [one_mul] at t
  exact ⟨hn,h4,by exact_mod_cast t⟩

theorem selected_entropy {d F : ℕ→ℕ}
    (above : Tendsto (fun n => (d n:ℝ)/Real.sqrt (2^n:ℕ)) atTop atTop)
    (sparse : Tendsto (fun n => ((2^n:ℕ):ℝ)/d n) atTop atTop)
    (selected : ∀ᶠ n in atTop, (attainingRows (Half n) (d n)).card ≤ F n ∧
      F n ≤ (irregularRows (Half n) (4*d n)).card) :
    Tendsto (fun n => Real.log (F n)/((d n:ℝ)*sliceLog n (d n))) atTop (𝓝 1) := by
  obtain ⟨grow,logs,cheap,_,ready⟩ := sparse_input_rates above sparse
  have pos : ∀ᶠ n in atTop, (0:ℝ) < d n := (grow.eventually_ge_atTop 1).mono (fun _ h => by exact_mod_cast h)
  apply log_sandwich (fun n => (d n:ℝ)) (fun n => (seedIndex n:ℝ)) (fun n => sliceLog n (d n))
    (fun n => Real.log (F n)) (fun n => Real.log (overhead (4*d n))) (Real.log 8+1) pos logs cheap (sparse_overhead_rate grow)
  filter_upwards [selected,ready] with n sel pre
  obtain ⟨p,a,_⟩ := sparse_intervals pre.1 pre.2.1 pre.2.2
  exact ⟨a.1.trans (cast_log_upper p.1 sel.1),(cast_log_upper (p.1.trans_le sel.1) sel.2).trans a.2.2⟩

end Green51SparseRootEntropy

#print axioms Green51SparseRootEntropy.sliceLog
#print axioms Green51SparseRootEntropy.sparse_input_rates
#print axioms Green51SparseRootEntropy.selected_entropy
