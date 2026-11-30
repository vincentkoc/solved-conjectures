import Green51PoissonEditTransfer
import Green51CriticalEditParameters
import Green51CriticalSliceExamples

/-! # The signed effect of every subcritical batch of adaptive root edits -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51SlicePoissonHistogram
namespace Green51RootedSumsetInfluence
open scoped Classical Pointwise

theorem original (d s H : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    {lam : ℝ} (positive : 0<lam)
    (mass : Tendsto (fun i => (s i:ℝ)^2/(2*(2:ℝ)^(d i))) atTop (𝓝 lam))
    (width : Tendsto (fun i => (d i:ℝ)*H i/s i) atTop (𝓝 0)) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun i => ((physical_failures (d i) (s i) (H i) lam ε).card:ℝ)/((2^(d i)).choose (s i):ℝ))
      atTop (𝓝 0) := by
  obtain ⟨K,par⟩ := critical_room d s gd positive mass
  have room : ∀ᶠ i in atTop,s i≤2^(d i) := par.mono fun _ h => h.2.2.1
  have pos : ∀ᶠ i in atTop,0< s i := (tendsto_atTop.mp gs) 1
  have low := dyadic_error d H s gd pos width
  have hε := low.eventually_lt_const (show 0<ε/2 by positivity)
  have density := sumset_density d s gd gs room positive.le mass (show 0<ε/2 by positivity)
  have cut := reciprocal_decay d gd (2*(2*K:ℝ)^(2*K)+2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using cut.add density)
  · exact Eventually.of_forall fun i => by positivity
  · filter_upwards [par,hε,pos] with i hn err sp
    obtain ⟨n0,big,sub,limited,sparse⟩ := hn
    have b := finite_confidence n0 big sub limited sparse
    have inc := physical_subset (n:=d i) (H:=H i) sp ep err.le (lam:=lam)
    have cnt := (card_le_card inc).trans (card_union_le ..)
    calc _ ≤ (((reliable_failures (d i) (s i)).card:ℝ)+(sumset_failures (d i) (s i) lam (ε/2)).card)/
          ((2^(d i)).choose (s i):ℝ) := by
            apply div_le_div_of_nonneg_right _ (by positivity);exact_mod_cast cnt
         _ ≤ _ := by rw [add_div];exact add_le_add b (le_refl _)

theorem dyadic_limit (c j : ℕ) (pc : 0<c) (H : ℕ→ℕ)
    (width : Tendsto (fun i : ℕ => ((2*i+j:ℕ):ℝ)*H i/(c*2^i:ℕ)) atTop (𝓝 0))
    {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun i : ℕ => ((physical_failures (2*i+j) (c*2^i) (H i) ((c:ℝ)^2/(2*2^j)) ε).card:ℝ)/
      ((2^(2*i+j)).choose (c*2^i):ℝ)) atTop (𝓝 0) := by
  have gn : Tendsto (fun i : ℕ => 2*i+j) atTop atTop :=
    tendsto_atTop_mono (fun i => show i≤2*i+j by omega) tendsto_id
  have gs : Tendsto (fun i : ℕ => c*2^i) atTop atTop := tendsto_atTop_mono
    (fun i : ℕ => Nat.le_mul_of_pos_left (2^i) pc) (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<2))
  apply original (fun i => 2*i+j) (fun i => c*2^i) H gn gs (by positivity) _ width ep
  simp only [dyadic_parameter]
  exact tendsto_const_nhds

end Green51RootedSumsetInfluence

#print axioms Green51RootedSumsetInfluence.original
#print axioms Green51RootedSumsetInfluence.dyadic_limit
