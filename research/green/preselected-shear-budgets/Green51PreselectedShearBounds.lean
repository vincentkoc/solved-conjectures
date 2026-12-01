import Green51FiniteCorrectionTails
import Green51FutureEventDistributions

/-! # Selection before sampling and upper deviation estimates for uniform finite populations -/

open scoped Pointwise

open Finset Green51RepairCapacity Green51BalancedOmissions Green51LabelledCoverPaths
open scoped Classical BigOperators

namespace Green51ShearLibraries

variable {X B : Type*} [Fintype X] [Nonempty X] [Fintype B] [Nonempty B]

theorem switch_mean (f : X → B → ℝ) :
    finite_mean (fun x => finite_mean (f x)) = finite_mean (fun b => finite_mean (fun x => f x b)) := by
  unfold finite_mean
  simp only [←sum_div,div_div]
  rw [sum_comm,mul_comm]

theorem choice_le_mean (f : B → ℝ) : ∃ b : B,f b≤finite_mean f := by
  obtain ⟨b,_,least⟩ := exists_min_image univ f univ_nonempty
  refine ⟨b,?_⟩
  calc f b = finite_mean (fun _ : B => f b) := (finite_mean_const (X:=B) (f b)).symm
       _ ≤ _ := finite_mean_mono (fun i => least i (mem_univ i))

theorem offline_choice (P : X → B → Prop) (bad : X → Prop) {r : ℝ} (pos : 0≤r)
    (local_bound : ∀ x,¬bad x → event_mean (P x)≤r) :
    ∃ b : B,event_mean (fun x => P x b)≤event_mean bad+r := by
  classical
  obtain ⟨b,le⟩ := choice_le_mean (fun b => event_mean (fun x => P x b))
  refine ⟨b,le.trans ?_⟩
  unfold event_mean
  rw [←switch_mean,←finite_mean_const (X:=X) r,←add_mean]
  apply finite_mean_mono
  intro x
  by_cases h : bad x
  · rw [if_pos h]
    exact (event_unit (P x)).2.trans (by linarith)
  · rw [if_neg h,zero_add]
    exact local_bound x h

theorem high_load (f : X → ℝ) {μ a : ℝ} (hi : μ<a) (first : finite_mean f=μ)
    (second : finite_mean (fun x => (f x)^2)≤μ*(μ+1)) :
    event_mean (fun x => a<f x)≤μ/(a-μ)^2 := by
  have var : finite_mean (fun x => (f x-μ)^2) ≤ μ := by
    have eq : (fun x => (f x-μ)^2)=(fun x => (f x)^2+(-2*μ)*f x+μ^2) := by funext x;ring
    rw [eq,add_mean,add_mean,finite_mean_mul,finite_mean_const,first]
    linarith
  apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hi))).mpr
  rw [mul_comm,event_mean,←finite_mean_mul]
  apply le_trans _ var
  apply finite_mean_mono
  intro x
  split_ifs with high
  · rw [mul_one]
    exact sq_le_sq' (by linarith) (by linarith)
  · simpa using sq_nonneg (f x-μ)

end Green51ShearLibraries

#print axioms Green51ShearLibraries.switch_mean
#print axioms Green51ShearLibraries.choice_le_mean
#print axioms Green51ShearLibraries.offline_choice
#print axioms Green51ShearLibraries.high_load
