import Green51DiscreteRankCorrelations
import Green51TripleCubicFrequencyLimits

/-! # recovering the eventual integer ranks from measured word frequencies -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51CubicRelationRanks
open scoped Topology

namespace Green51TripleCubicSpectra

theorem law_convergence (a b c : ℕ → ℕ) (A B C : ℕ) :
    (∀ w : Fin 3 → F,Tendsto (fun n => law (a n) (b n) (c n) w) atTop (𝓝 (law A B C w))) ↔
    ∀ᶠ n in atTop,a n=A ∧ b n=B ∧ c n=C := by
  constructor
  · intro h
    have affine (w : Fin 3 → F) : Tendsto (fun n => 4*(law (a n) (b n) (c n) 0+law (a n) (b n) (c n) w)-1)
        atTop (𝓝 (4*(law A B C 0+law A B C w)-1)) :=
      (tendsto_const_nhds.mul ((h 0).add (h w))).sub tendsto_const_nhds
    have x := affine ![0,0,1]
    have y := affine ![0,1,0]
    have z := affine ![1,0,0]
    simp only [recover_first] at x
    simp only [recover_second] at y
    simp only [recover_third] at z
    filter_upwards [(dyadic_limit a A).mp x,(dyadic_limit b B).mp y,(dyadic_limit c C).mp z] with n ha hb hc
    exact ⟨ha,hb,hc⟩
  · intro h w
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [h] with n hn
    rw [hn.1,hn.2.1,hn.2.2]

theorem recover_observed (P : ℕ → (Fin 3 → F) → ℝ) (a b c : ℕ → ℕ) (A B C : ℕ)
    (err : ∀ w,Tendsto (fun n => P n w-law (a n) (b n) (c n) w) atTop (𝓝 0)) :
    (∀ w,Tendsto (fun n => P n w) atTop (𝓝 (law A B C w))) ↔ ∀ᶠ n in atTop,a n=A ∧ b n=B ∧ c n=C := by
  rw [←law_convergence]
  constructor
  · intro lim w
    simpa only [sub_sub_cancel,sub_zero] using (lim w).sub (err w)
  · intro lim w
    simpa only [sub_add_cancel,zero_add] using (err w).add (lim w)

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.law_convergence
#print axioms Green51TripleCubicSpectra.recover_observed
