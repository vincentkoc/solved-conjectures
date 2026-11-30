import Green51StarRankRealization

/-! # The least binary label dimension is asymptotic to the number of vertices -/

open scoped Pointwise

open Finset Filter Module Green53ParityThreshold
open scoped Topology Classical
namespace Green51BoundaryRank

def Achievable (w n : ℕ) : Prop :=
  ∃ Q : Fin w → Fin w → Word n,(∀ i j,Q i j=Q j i) ∧ ∀ Y k,Reaches Q Y 0 k → Y.card≤ k

theorem achievable (w : ℕ) : Achievable w w := by
  refine ⟨fun i j => indicator {i,j},fun i j => congrArg indicator (pair_comm i j),?_⟩
  intro Y k word
  simpa [weight] using vertex_labels_dominate w Y 0 k word

noncomputable def minimum (w : ℕ) := Nat.find (show ∃ n,Achievable w n from ⟨w,achievable w⟩)

theorem minimum_spec (w : ℕ) : Achievable w (minimum w) := Nat.find_spec _

theorem minimum_le_vertices (w : ℕ) : minimum w≤ w := Nat.find_min' _ (achievable w)

theorem minimum_ratio : Tendsto (fun w : ℕ => (minimum w:ℝ)/(w:ℝ)) atTop (𝓝 1) := by
  have lower (s w : ℕ) : s*w≤(s+1)*minimum w+s*(4*2^s+1) := by
    obtain ⟨Q,sym,zero⟩ := minimum_spec w
    simpa using zero_syndrome_budget Q sym univ (fun Y _ k => zero Y k) s
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have h := asymptotic_rank (v:=fun w : ℕ => w) (d:=minimum) tendsto_id lower
      (show (a+1)/2<1 by linarith)
    filter_upwards [h,eventually_ge_atTop 1] with w hw hp
    have pos : 0<(w:ℝ) := by exact_mod_cast (show 0< w by omega)
    exact (lt_div_iff₀ pos).mpr ((mul_lt_mul_of_pos_right (show a<(a+1)/2 by linarith) pos).trans_le hw)
  · intro b hb
    filter_upwards [eventually_ge_atTop 1] with w hp
    have pos : 0<(w:ℝ) := by exact_mod_cast (show 0< w by omega)
    have bound : (minimum w:ℝ)≤ w := by exact_mod_cast minimum_le_vertices w
    exact (div_le_one pos).mpr bound |>.trans_lt hb

end Green51BoundaryRank

#print axioms Green51BoundaryRank.achievable
#print axioms Green51BoundaryRank.minimum_spec
#print axioms Green51BoundaryRank.minimum_le_vertices
#print axioms Green51BoundaryRank.minimum_ratio
