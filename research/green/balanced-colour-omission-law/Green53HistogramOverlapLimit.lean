import Green53FiniteMeanContinuity
import Green51OmissionProcessVariation

/-! # Total variation from the mean-square limits of individual histogram bins -/

open scoped Pointwise

open Finset Filter Real
open scoped Classical Topology
namespace Green51BalancedOmissions

theorem histogram_overlap_limit {X : ℕ → Type*} [∀ n,Fintype (X n)] [∀ n,Nonempty (X n)]
    (m : ℕ → ℕ) (grow : Tendsto m atTop atTop) (f : ∀ n,X n → ℕ → ℝ) (p : ℕ → ℝ)
    (fnn : ∀ n x b,0≤f n x b) (pnn : ∀ b,0≤p b)
    (norm : ∀ n x,∑ b∈range (m n),f n x b=1)
    (tail : Tendsto (fun k => ∑ b∈range k,p b) atTop (𝓝 1))
    (mse : ∀ b,Tendsto (fun n => finite_mean (fun x => (f n x b-p b)^2)) atTop (𝓝 0)) :
    Tendsto (fun n => finite_mean (fun x => ∑ b∈range (m n),min (f n x b) (p b))) atTop (𝓝 1) := by
  have lim (k : ℕ) : Tendsto (fun n => finite_mean (fun x => ∑ b∈range k,min (f n x b) (p b))) atTop
      (𝓝 (∑ b∈range k,p b)) := by
    simp_rw [finite_mean_sum]
    exact tendsto_finsetSum _ fun b _ => mean_min_limit (fun n x => f n x b) (p b) (mse b)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨k,hk⟩ := (tail.eventually_const_lt ha).exists
    filter_upwards [(lim k).eventually_const_lt hk,grow.eventually_ge_atTop k] with n hn large
    apply hn.trans_le
    apply finite_mean_mono
    intro x
    exact sum_le_sum_of_subset_of_nonneg (range_mono large) (fun b _ _ => le_min (fnn n x b) (pnn b))
  · intro a ha
    apply Eventually.of_forall
    intro n
    apply lt_of_le_of_lt _ ha
    calc _ ≤ finite_mean (fun x : X n => ∑ b∈range (m n),f n x b) :=
              finite_mean_mono fun x => sum_le_sum fun b _ => min_le_left ..
         _ = 1 := by simp only [norm,finite_mean_const]

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.histogram_overlap_limit
