import Green33VariableIntervalCells

/-! One separating cut suffices inside each narrow class of part sizes,
even when every pair chooses its own admissible interval length. -/
open Finset
namespace Green33GeometricCells
open Green33IntervalBlocks
variable {N:ℕ} [NeZero N] {ι β:Type*}

theorem band_separator (W:ι→Finset (ZMod N)) (band:ι→β) (b:β)
    (ratio:∀ i j,band i=band j→0<(W i).card→0<(W j).card→1000*(W i).card≤1001*(W j).card) :
    ∃ c:ι→Prop,∀ i j,band i=b→band j=b→(∃ L,qualifies (W i) (W j) L)→(c i ↔ ¬c j) := by
  classical
  let lengths:Finset ℕ := (range (N+1)).filter (fun L=>∃ i j,band i=b ∧ band j=b ∧ qualifies (W i) (W j) L)
  have belongs {i j:ι} {L:ℕ} (hi:band i=b) (hj:band j=b) (h:qualifies (W i) (W j) L) :
      L∈lengths := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (admissible_le h.2.1)),i,j,hi,hj,h⟩
  by_cases existsLength:lengths.Nonempty
  · let J:=lengths.max' existsLength
    obtain ⟨u,v,ub,vb,ref⟩ := (mem_filter.mp (show J∈lengths from max'_mem ..)).2
    obtain ⟨c,cut⟩ := width_cut W ref.1 ref.2.1
    refine ⟨c,?_⟩
    rintro i j ib jb ⟨L,h⟩
    have maxL : L≤J := le_max' _ _ (belongs ib jb h)
    obtain ⟨up,vp⟩ := nonempty_inputs ref
    obtain ⟨ip,jp⟩ := nonempty_inputs h
    exact cut i j (enlarge_interval h ref maxL (ratio u i (ub.trans ib.symm) up ip)
      (ratio v j (vb.trans jb.symm) vp jp))
  · refine ⟨fun _=>False,?_⟩
    rintro i j ib jb ⟨L,h⟩
    exact (existsLength ⟨L,belongs ib jb h⟩).elim

#print axioms band_separator
end Green33GeometricCells
