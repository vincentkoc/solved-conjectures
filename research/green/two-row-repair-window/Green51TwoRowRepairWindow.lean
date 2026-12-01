import Green51TunedRepairCapacity
import Green51TunedRepairSuccess

/-! # Two adjacent candidate row counts for adaptive correction of the cubic graph family -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51SparseOrbitCounts Green51PowerOrbitOptima
open Green51RandomCubicWindow Green51AdaptiveShearRepair Green51SparseCoverTime Green51BalancedOmissions Green51CubicStoppingTimes
open Green51LabelledCoverPaths
open scoped Classical Topology

namespace Green51RepairCapacity

variable {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)] [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)]

theorem sparse_two_row_window (m e : ℕ → ℕ) (go : Tendsto m atTop atTop) (hm : ∀ i,2 ≤ m i)
    (dim : ∀ i,Fintype.card (K i)=2^m i)
    (thin : Tendsto (fun i => ((orbit (K i) (2^(e i+m i)-3)).card:ℝ)/Fintype.card (K i)) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ, (∀ i,m i ≤ n i ∧ n i≤2*m i) ∧
      (∀ i,let T := tunedMass (orbitError (K i) (2^(e i+m i)-3))
           T/2≤loadAt (K i) (m i) (e i) (n i) ∧ loadAt (K i) (m i) (e i) (n i)≤T) ∧
      (∀ z : (i : ℕ) → (Fin (n i-2) → (K i)ˣ×K i) → Fin (n i-2) → K i,
        Tendsto (fun i => event_mean (fun u => shatters (m i) (e i) (z i u) u)) atTop (𝓝 0)) ∧
      (∀ z : (i : ℕ) → (Fin (n i) → (K i)ˣ×K i) → Fin (n i) → K i,
        Tendsto (fun i => event_mean (fun u => ¬shatters (m i) (e i) (z i u) u)) atTop (𝓝 0)) ∧
      (∀ (z : (i : ℕ) → ℕ → K i) (extra : ℕ),
        Tendsto (fun i => prefixChance (z i) (e i) (n i+extra)) atTop (𝓝 0)) := by
  let ε := fun i => orbitError (K i) (2^(e i+m i)-3)
  let v := fun i => -Real.log (ε i)
  have vanish : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,orbitError,add_zero] using thin.add (sparse_index_limit m e go hm dim)
  have pos := fun i => (orbit_error_size (K:=K i) (2^(e i+m i)-3)).1
  have log := Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨vanish,Eventually.of_forall pos⟩)
  have grow : Tendsto v atTop atTop := tendsto_neg_atBot_atTop.comp log
  choose n below above lower upper using fun i => tuned_rows (K:=K i) (dim i) (e i)
  have range : ∀ᶠ i in atTop, (7/16)*v i≤loadAt (K i) (m i) (e i) (n i) ∧
      loadAt (K i) (m i) (e i) (n i)≤(7/8)*v i := by
    filter_upwards [grow.eventually_ge_atTop 2] with i vi
    have eq : tunedMass (ε i)=(7/8)*v i := max_eq_right (by linarith)
    have lo := lower i
    have hi := upper i
    change tunedMass (ε i)/2≤_ at lo
    change _≤tunedMass (ε i) at hi
    rw [eq] at lo hi
    exact ⟨by linarith,hi⟩
  refine ⟨n,fun i => ⟨below i,above i⟩,fun i => ⟨lower i,upper i⟩,?_,?_,?_⟩
  · intro z
    have cost := sampling_cost (K:=K) m (fun i => n i-2) go dim (fun i => (Nat.sub_le _ _).trans (above i))
    have decay := decay_profile.comp grow
    apply squeeze_zero' (Eventually.of_forall (fun i => (event_unit _).1)) _
      (show Tendsto (fun i => ((n i-2:ℕ):ℝ)/Fintype.card (K i)+(160/v i+(2+28*v i)*Real.exp (-v i/15))) atTop (𝓝 0) by simpa only [Function.comp_def,add_zero] using cost.add decay)
    filter_upwards [range,go.eventually_ge_atTop 256,grow.eventually_ge_atTop 2] with i h big vp
    have step := two_earlier (K:=K i) (m i) (e i) ((hm i).trans (below i))
    apply tuned_capacity_bound big (dim i) (e i) (z i) (show 0<v i by linarith)
    · rw [step];linarith [h.1]
    · rw [step];linarith [h.2]
  · intro z
    have cost := sampling_cost (K:=K) m n go dim above
    have up := grow.atTop_div_const (by norm_num : (0:ℝ)<8)
    have small : Tendsto (fun i => Real.exp (-v i/8)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,neg_div] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp up)
    apply squeeze_zero' (Eventually.of_forall (fun i => (event_unit _).1)) _
      (show Tendsto (fun i => (n i:ℝ)/Fintype.card (K i)+2*Real.exp (-v i/8)) atTop (𝓝 0) by
        simpa only [mul_zero,add_zero] using cost.add (small.const_mul 2))
    filter_upwards [range] with i h
    exact tuned_failure_bound (hm i) (dim i) (e i) (z i) h.2
  · apply blind_failure m e n hm dim
    exact tendsto_atTop_mono' atTop (range.mono (fun i h => h.1)) (grow.const_mul_atTop (by norm_num : (0:ℝ)<7/16))

end Green51RepairCapacity

#print axioms Green51RepairCapacity.sparse_two_row_window
