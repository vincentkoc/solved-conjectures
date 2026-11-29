import Green51FibreGraphCounts
import Green51FibrePrefixLimits

/-! # The limiting singleton frequency of actual graph sumsets -/

open Filter
open scoped Topology
namespace Green51FibreLaws

noncomputable def frequency {m : ℕ} (g : Graph m) : ℝ := (singleTargets g:ℝ)/2^(2*m-2)

theorem exponent_bound (b : ℕ → Bool) (i : ℕ) : i+1 ≤ bits b i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => simp only [bits];omega

theorem graph_frequencies (b : ℕ → Bool) :
    ∃ graphs : (i : ℕ) → Graph (bits b (i+2)),
      (∀ i, raw b (i+2)-frequency (graphs i)=budget b (i+2)) ∧
      (∀ i, frequency (graphs i) ≤ singletonLimit b ∧
        singletonLimit b ≤ frequency (graphs i)+budget b (i+2)) ∧
      Monotone (fun i => frequency (graphs i)) ∧
      Tendsto (fun i => frequency (graphs i)) atTop (𝓝 (singletonLimit b)) := by
  have build (i : ℕ) := realize (stages b (i+2)) (by have := exponent_bound b (i+2);omega)
  let g (i : ℕ) := (build i).choose
  have eq (i : ℕ) : raw b (i+2)-frequency (g i)=budget b (i+2) := by
    have card := (build i).choose_spec.1
    have re : (singleTargets (g i):ℝ)+1=single (stages b (i+2)) := by exact_mod_cast card
    rw [budget_eq,raw,frequency,←re]
    simp only [targets,Nat.cast_pow,Nat.cast_ofNat]
    ring
  have bounds (i : ℕ) : frequency (g i) ≤ singletonLimit b ∧ singletonLimit b ≤ frequency (g i)+budget b (i+2) := by
    obtain ⟨lo,hi⟩ := limit_error b (i+2)
    exact ⟨by linarith [eq i],by linarith [eq i]⟩
  refine ⟨g,eq,bounds,monotone_nat_of_le_succ (fun i => ?_),?_⟩
  · have r := raw_step b (i+2)
    have bound := (weight_bounds b (i+2)).2
    linarith [eq i,eq (i+1)]
  · have shift : Tendsto (fun i:ℕ => i+2) atTop atTop := (strictMono_nat_of_lt_succ (f:=fun i : ℕ => i+2) (fun i => by omega)).tendsto_atTop
    have h := ((raw_limit b).comp shift).sub ((budget_vanishes b).comp shift)
    have rewrite (i) : frequency (g i)=raw b (i+2)-budget b (i+2) := by linarith [eq i]
    simpa only [rewrite,Function.comp_apply,sub_zero] using h

end Green51FibreLaws
#print axioms Green51FibreLaws.graph_frequencies
