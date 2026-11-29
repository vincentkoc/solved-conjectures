import Green51CriticalPoissonLaw
import Green51HereditaryRowSizes

/-! # Hereditary cumulative events for missing nonzero directions -/

open scoped Pointwise

namespace Green51PoissonRows
open Green51HyperplaneAsymptotic Green51BoundaryPairs Finset Filter Real
open scoped Classical Pointwise Topology
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

noncomputable def tailRows (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (b : ℕ) := univ.filter fun B : Finset V => b≤(missing B).card

theorem tail_down (b : ℕ) {A B : Finset V} (sub : A⊆B) (hb : B∈tailRows V b) : A∈tailRows V b := by
  have incl : missing B ⊆ missing A := by
    intro u h
    have d := (mem_missing B u).1 h
    exact (mem_missing A u).2 ⟨d.1,fun g => d.2 (Finset.add_subset_add sub sub g)⟩
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2.trans (card_le_card incl)⟩

theorem tail_balance (b : ℕ) (p : ℝ) :
    mass p (tailRows V b)+(∑ j∈range b,pointMass V j p)=1 := by
  induction b with
  | zero => simp [tailRows,total_mass]
  | succ b ih =>
    let R := tailRows V b
    have eq : R.filter (fun B => (missing B).card=b)=univ.filter (fun B : Finset V => (missing B).card=b) := by
      ext B
      simp [R,tailRows]
      omega
    have rem : R.filter (fun B => (missing B).card≠b)=tailRows V (b+1) := by
      ext B
      simp only [R,tailRows,mem_filter,mem_univ,true_and]
      omega
    have step := mass_split p R (fun B => (missing B).card=b)
    rw [eq,rem] at step
    change pointMass V b p + mass p (tailRows V (b+1))=mass p (tailRows V b) at step
    rw [sum_range_succ]
    linarith

noncomputable def poissonTail (rate : ℝ) (b : ℕ) :=
  1-∑ j∈range b,rate^j/j.factorial * Real.exp (-rate)

theorem critical_tail (p : ℕ → ℝ) (positive : ∀ᶠ n in atTop, 0≤p n) {t : ℝ}
    (center : Tendsto (fun n => (volume n:ℝ)*(p n)^2/2-Real.log (volume n)) atTop (𝓝 t)) (b : ℕ) :
    Tendsto (fun n => mass (p n) (tailRows (Half n) b)) atTop (𝓝 (poissonTail (Real.exp (-t)) b)) := by
  have h := tendsto_finsetSum (range b) fun j _ => critical_point_mass p positive center j
  apply ((tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub h).congr
  intro n
  linarith [tail_balance (V:=Half n) b (p n)]

end Green51PoissonRows

#print axioms Green51PoissonRows.tailRows
#print axioms Green51PoissonRows.tail_down
#print axioms Green51PoissonRows.tail_balance
#print axioms Green51PoissonRows.poissonTail
#print axioms Green51PoissonRows.critical_tail
