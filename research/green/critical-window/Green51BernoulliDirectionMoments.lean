import Green51JointAvoidanceLog
import Green51MissingDirectionMoments

/-! # Two-sided factorial moment bounds for the number of missing directions -/

open scoped Pointwise

namespace Green51PoissonRows
open Green51DirectionCounts Finset Real
open scoped Classical
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]

noncomputable def moment (V : Type*) [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    (j : ℕ) (p : ℝ) : ℝ :=
  ∑ S∈(dirs V).powersetCard j,survival S p

theorem moment_zero (p : ℝ) : moment V 0 p=1 := by
  simp [moment,survival,total_mass]

theorem factorial_bound (j : ℕ) (non : 0<j) {p : ℝ} (lo : 0≤p) (hi : p<1)
    (small : (slopeBudget j:ℝ)*p^2≤1/2) :
    let h := (Fintype.card V:ℝ)
    let main := -(j:ℝ)*h*p^2/2
    let err := (logBudget j:ℝ)*h*p^3
    (((Fintype.card V-1).choose j:ℕ):ℝ)*Real.exp (main-err) ≤ moment V j p ∧
    moment V j p ≤ (((Fintype.card V-1).choose j:ℕ):ℝ)*Real.exp (main+err) := by
  classical
  intro h main err
  let T := (dirs V).powersetCard j
  have cnt : T.card=(Fintype.card V-1).choose j := by simp [T,dirs]
  have one (S : Finset V) (yes : S∈T) :
      Real.exp (main-err)≤survival S p ∧ survival S p≤Real.exp (main+err) := by
    obtain ⟨sub,sc⟩ := mem_powersetCard.mp yes
    have nz : 0∉S := fun z => (mem_erase.mp (sub z)).1 rfl
    have hS : S.Nonempty := card_pos.mp (by omega)
    have m := joint_log_bound S nz hS lo hi (sc ▸ small)
    rw [sc] at m
    obtain ⟨neg,pos⟩ := abs_le.mp m.2
    have lower : main-err ≤ Real.log (survival S p) := by dsimp [main,err,h]; linarith
    have upper : Real.log (survival S p) ≤ main+err := by dsimp [main,err,h]; linarith
    simpa [Real.exp_log m.1] using And.intro (Real.exp_le_exp.mpr lower) (Real.exp_le_exp.mpr upper)
  constructor
  · calc
      _ = ∑ _S∈T, Real.exp (main-err) := by simp [cnt]
      _ ≤ _ := sum_le_sum fun S yes => (one S yes).1
  · calc
      _ ≤ ∑ _S∈T, Real.exp (main+err) := sum_le_sum fun S yes => (one S yes).2
      _ = _ := by simp [cnt]

end Green51PoissonRows

#print axioms Green51PoissonRows.moment
#print axioms Green51PoissonRows.moment_zero
#print axioms Green51PoissonRows.factorial_bound
