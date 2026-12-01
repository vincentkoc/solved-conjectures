import Green51ClosedDyadicCorrelations
import Green51CubicRankRecovery

/-! # three observable coordinates for a limiting joint distribution -/

open scoped Pointwise

open Filter Green51FibreBalance
open scoped Topology

namespace Green51TripleCubicSpectra

noncomputable def mix (x y z : ℝ) (w : Fin 3 → F) : ℝ :=
  (1+(sign (w 0+w 1):ℝ)*x+(sign (w 0+w 2):ℝ)*y+(sign (w 1+w 2):ℝ)*z)/8

noncomputable def amplitude (P : (Fin 3 → F) → ℝ) (w : Fin 3 → F) : ℝ := 4*(P 0+P w)-1

theorem law_weights (a b c : ℕ) : law a b c=mix (weight a) (weight b) (weight c) := by
  funext w
  simp only [law,mix,weight,div_eq_mul_inv,one_mul]

theorem coordinates (a b c : ℕ → ℕ) (P : (Fin 3 → F) → ℝ)
    (lim : ∀ w,Tendsto (fun n => law (a n) (b n) (c n) w) atTop (𝓝 (P w))) :
    Tendsto (fun n => weight (a n)) atTop (𝓝 (amplitude P ![0,0,1])) ∧
    Tendsto (fun n => weight (b n)) atTop (𝓝 (amplitude P ![0,1,0])) ∧
    Tendsto (fun n => weight (c n)) atTop (𝓝 (amplitude P ![1,0,0])) := by
  have affine (w : Fin 3 → F) : Tendsto (fun n => 4*(law (a n) (b n) (c n) 0+law (a n) (b n) (c n) w)-1)
      atTop (𝓝 (amplitude P w)) := (tendsto_const_nhds.mul ((lim 0).add (lim w))).sub tendsto_const_nhds
  exact ⟨by simpa only [recover_first,weight] using affine ![0,0,1],
    by simpa only [recover_second,weight] using affine ![0,1,0],
    by simpa only [recover_third,weight] using affine ![1,0,0]⟩

theorem mix_limit (a b c : ℕ → ℕ) {x y z : ℝ} (hx : Tendsto (fun n => weight (a n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => weight (b n)) atTop (𝓝 y)) (hz : Tendsto (fun n => weight (c n)) atTop (𝓝 z))
    (w : Fin 3 → F) : Tendsto (fun n => law (a n) (b n) (c n) w) atTop (𝓝 (mix x y z w)) := by
  simp only [law_weights,mix]
  exact (((tendsto_const_nhds.add (tendsto_const_nhds.mul hx)).add (tendsto_const_nhds.mul hy)).add
    (tendsto_const_nhds.mul hz)).div_const 8

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.law_weights
#print axioms Green51TripleCubicSpectra.coordinates
#print axioms Green51TripleCubicSpectra.mix_limit
