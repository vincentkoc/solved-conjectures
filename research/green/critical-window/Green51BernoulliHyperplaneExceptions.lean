import Green51WeightedDirectionIncidence

/-! # Exact probability balance for true hyperplane nonsumsets and the empty row -/

open scoped Pointwise

namespace Green51PoissonRows
open Green51BoundaryPairs Green51HyperplaneRoots Green51ProfileLaws Finset
open scoped Pointwise Classical
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

noncomputable def exceptionProbability (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [DecidableEq V] (p : ℝ) := mass p (badPatterns V)

theorem exception_balance (large : 1<Fintype.card V) (p : ℝ) :
    exceptionProbability V p + pointMass V 0 p + (1-p)^(Fintype.card V)=1 := by
  classical
  let R := univ.filter fun B : Finset V => (missing B).Nonempty
  have R0 : R=insert ∅ (badPatterns V) := by
    ext B
    simp [R,missing,hit_row large]
  have D0 : univ.filter (fun B : Finset V => ¬(missing B).Nonempty) =
      univ.filter (fun B : Finset V => (missing B).card=0) := by ext; simp
  have no : (∅:Finset V)∉badPatterns V := by simp [badPatterns,hyperplane_recognition]
  have cmp := mass_split p (univ : Finset (Finset V)) (fun B => (missing B).Nonempty)
  change mass p R + _ = _ at cmp
  rw [D0,R0,total_mass] at cmp
  unfold mass at cmp
  rw [sum_insert no] at cmp
  have emptyW : rowWeight p (∅:Finset V)=(1-p)^Fintype.card V := by simp [rowWeight]
  rw [emptyW] at cmp
  unfold pointMass exceptionProbability mass
  linarith

end Green51PoissonRows

#print axioms Green51PoissonRows.exceptionProbability
#print axioms Green51PoissonRows.exception_balance
