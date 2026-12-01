import Erdos510OddRelationCounts
import Erdos510OddCountStability

/-! For a shallow minimum, every odd length at least three must carry a
quantitative excess of signed returns. Counts use ordered signs and allow
repeated letters, as in the Fourier power expansion. -/

open Finset Erdos510CosineGridFrequencies Erdos510OddRelationCounts Erdos510OddCountStability

namespace Erdos510ShallowCosineReturns

theorem sharp_count (A : Finset ℕ) (hz : 0∉A) (r : ℕ) (b : ℝ) (hb : 0<b)
    (supp : ∀ θ : ℝ,-b ≤ 2*∑ a ∈ A,Real.cos (a*θ)) :
    b^2*((2*(A.card:ℝ))/b)^(2*r+1) ≤
      (2*(A.card:ℝ)+b^2)*((returns A (2*r+1)).card:ℝ)+(2*(A.card:ℝ))*b^(2*r+1) := by
  have h := variance_bound (fun i : ↥A => i.val) (fun _ => 1)
    (fun i => Nat.pos_of_ne_zero (fun eq => hz (eq ▸ i.property))) Subtype.val_injective r b hb
    (fun θ => by simpa only [wave_sum] using supp θ)
    (v:=2*(A.card:ℝ)) (by simp)
  simpa only [cardinal] using h

theorem abundant (A : Finset ℕ) (hn : A.Nonempty) (hz : 0∉A)
    (j : ℕ) (u : ℝ) (hu : 0<u) (small : u≤1/2)
    (supp : ∀ θ : ℝ,-u*Real.sqrt (2*A.card)/2 ≤ ∑ a ∈ A,Real.cos (a*θ)) :
    (Real.sqrt (2*A.card))^(2*j+3) ≤ 4*u^(2*j+1)*((returns A (2*j+3)).card:ℝ) := by
  let t := Real.sqrt (2*A.card)
  have ht : 0<t := by
    have pos : 0<(A.card:ℝ) := by exact_mod_cast card_pos.mpr hn
    exact Real.sqrt_pos.mpr (mul_pos (by norm_num) pos)
  have tsq : t^2=2*(A.card:ℝ) := Real.sq_sqrt (by positivity)
  have h := sharp_count A hz (j+1) (u*t) (mul_pos hu ht) (fun θ => by
    have hθ := supp θ
    change -u*t/2 ≤ _ at hθ
    linarith)
  rw [← tsq,show 2*(j+1)+1=(2*j+1)+2 by omega] at h
  exact shallow hu small ht (Nat.cast_nonneg _) (2*j+1) h

end Erdos510ShallowCosineReturns
