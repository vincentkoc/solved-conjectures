import Green51FiniteIncidenceMoments
import Green51PoissonPartialLimits

/-! # Poisson inversion for arbitrary finite uniform samples -/

open scoped Pointwise

open Finset Filter Real Green51PoissonRows
open scoped Topology BigOperators Classical
namespace Green51BalancedOmissions

noncomputable def sample_partial {X : Type*} [Fintype X] (f : X → ℕ) (b s : ℕ) : ℝ :=
  ∑ j∈range (s+1),sieveTerm b j*finite_mean (fun x => ((f x).choose (b+j):ℝ))

theorem sample_brackets {X : Type*} [Fintype X] (f : X → ℕ) (b s : ℕ) :
    sample_partial f b (2*s+1) ≤ event_mean (fun x => f x=b) ∧
    event_mean (fun x => f x=b) ≤ sample_partial f b (2*s) := by
  have exchange (k : ℕ) : sample_partial f b k =
      finite_mean (fun x => ∑ j∈range (k+1),sieveTerm b j*((f x).choose (b+j):ℝ)) := by
    unfold sample_partial
    rw [finite_mean_sum]
    simp_rw [finite_mean_mul]
  rw [exchange,exchange]
  constructor
  · apply finite_mean_mono
    intro x
    by_cases h : f x=b <;> simpa only [h,if_pos,if_neg,add_assoc] using (row_bracket (f x) b s).1
  · apply finite_mean_mono
    intro x
    by_cases h : f x=b <;> simpa only [h,if_pos,if_neg] using (row_bracket (f x) b s).2

theorem point_law_of_moments {X : ℕ → Type*} [∀ n,Fintype (X n)] (f : ∀ n,X n → ℕ)
    (lam : ℝ) (mom : ∀ r,Tendsto (fun n => finite_mean (fun x => ((f n x).choose r:ℝ))) atTop
       (𝓝 (lam^r/(r.factorial:ℝ)))) (b : ℕ) :
    Tendsto (fun n => event_mean (fun x => f n x=b)) atTop (𝓝 (lam^b/b.factorial*exp (-lam))) := by
  have part (s : ℕ) : Tendsto (fun n => sample_partial (f n) b s) atTop (𝓝 (poissonPartial lam b s)) := by
    unfold sample_partial poissonPartial
    rw [mul_sum]
    simp_rw [←coefficient_product]
    exact tendsto_finsetSum _ fun j _ => (mom (b+j)).const_mul _
  have even : Tendsto (fun s : ℕ => 2*s) atTop atTop := tendsto_atTop_mono (f:=id) (fun s => by dsimp; omega) tendsto_id
  have odd : Tendsto (fun s : ℕ => 2*s+1) atTop atTop := tendsto_atTop_mono (f:=fun s : ℕ => 2*s) (fun s => by omega) even
  have ser := poisson_series_limit lam b
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨s,hs⟩ := ((ser.comp odd).eventually_const_lt hx).exists
    filter_upwards [(part (2*s+1)).eventually_const_lt hs] with n h
    exact h.trans_le (sample_brackets (f n) b s).1
  · intro x hx
    obtain ⟨s,hs⟩ := ((ser.comp even).eventually_lt_const hx).exists
    filter_upwards [(part (2*s)).eventually_lt_const hs] with n h
    exact ((sample_brackets (f n) b s).2).trans_lt h

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.sample_partial
#print axioms Green51BalancedOmissions.sample_brackets
#print axioms Green51BalancedOmissions.point_law_of_moments
