import Green51EvenCubicRareCoverLaw

/-! # the limiting frequency for growing families in even binary fields -/

open scoped Pointwise

open Filter Green51FibreBalance
open scoped Topology

namespace Green51EvenRelationCovers

theorem sequence_law (K I : ℕ → Type*) [∀ j,Field (K j)] [∀ j,CharP (K j) 2]
    [∀ j,Algebra F (K j)] [∀ j,Fintype (K j)] [∀ j,Fintype (I j)] [∀ j,DecidableEq (K j)]
    (m e : ℕ → ℕ) (z : ∀ j,I j → K j) (dim : ∀ j,Module.finrank F (K j) = m j)
    (grow : Tendsto (fun j => Fintype.card (K j)) atTop atTop)
    (window : ∀ᶠ j in atTop, Even (m j) ∧ 3 ≤ Fintype.card (I j) ∧
      2*(Fintype.card (I j)+3)+6*Nat.sqrt (m j) ≤ m j) :
    Tendsto (fun j => coverProbability (z j) (e j) * (Fintype.card (K j) : ℝ)^2 /
      ((2^(Fintype.card (I j)-1)-Fintype.card (I j) : ℕ):ℝ)) atTop (𝓝 1) := by
  have qgrow := (tendsto_natCast_atTop_atTop (R := ℝ)).comp grow
  have d : Tendsto (fun j => (Fintype.card (K j):ℝ)-1) atTop atTop :=
    Filter.Tendsto.atTop_add qgrow (tendsto_const_nhds (x := (-1:ℝ)))
  have small : Tendsto (fun j => 3/((Fintype.card (K j):ℝ)-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop d
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [window,small.eventually_lt_const he] with j hj limit
  rw [Real.dist_eq]
  exact (rare_law (dim j) hj.1 (z j) (e j) hj.2.1 hj.2.2).trans_lt limit

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.sequence_law
