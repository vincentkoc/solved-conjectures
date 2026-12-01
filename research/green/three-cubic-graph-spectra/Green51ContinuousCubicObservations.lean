import Green51CubicGraphLimitingSpectrum
import Green51CubicModelCompactness

/-! # the range of every continuous statistic on joint membership frequencies -/

open scoped Pointwise

open Filter Green51FibreBalance
open scoped Topology

namespace Green51TripleCubicSpectra

variable (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,Fintype (K n)] [∀ n,CharP (K n) 2]
  [∀ n,Algebra F (K n)] [∀ n,DecidableEq (K n)]

def StatisticLimit (u : ∀ n,K n) (z : ∀ n,Fin 3 → K n) (g : ((Fin 3 → F) → ℝ) → ℝ) (v : ℝ) : Prop :=
  ∃ L : ∀ n,K n →ₗ[F] (Fin 3 → K n),Tendsto (fun n => Module.finrank F (K n)-maximumRank (L n)*8) atTop atTop ∧
    Tendsto (fun n => g (observed (u n) (z n) (L n))) atTop (𝓝 v)

theorem continuous_test (esc : Tendsto (fun n => Module.finrank F (K n)) atTop atTop)
    (u : ∀ n,K n) (z : ∀ n,Fin 3 → K n) (nu : ∀ n,u n≠0) (g : ((Fin 3 → F) → ℝ) → ℝ)
    (continuous : Continuous g) (v : ℝ) : StatisticLimit K u z g v ↔ ∃ P,Admissible P ∧ g P=v := by
  constructor
  · rintro ⟨L,gap,lim⟩
    let a := fun n => rankOf (differenceMap (L n) 0 1)
    let b := fun n => rankOf (differenceMap (L n) 0 2)
    let c := fun n => rankOf (differenceMap (L n) 1 2)
    have r (n : ℕ) : PairRanks (L n) (a n) (b n) (c n) := ⟨rfl,rfl,rfl⟩
    have tr (n : ℕ) : Triangle (a n) (b n) (c n) := by
      obtain ⟨f,h,ef,eh,es⟩ := pair_ranks_fit (L n) (r n)
      rw [←ef,←eh,←es]
      exact rank_triangle f h
    obtain ⟨P,good,φ,strict,sub⟩ := subsequence a b c tr
    have whole : Tendsto (fun n => observed (u (φ n)) (z (φ n)) (L (φ n))) atTop (𝓝 P) := by
      apply tendsto_pi_nhds.mpr
      intro w
      have err := (model_error K u z nu L a b c _ _ (fun _ => rfl) r (fun n => maximum_bounds (r n)) gap w).comp
        strict.tendsto_atTop
      simpa only [Function.comp_apply,sub_add_cancel,zero_add] using err.add (sub w)
    exact ⟨P,good,tendsto_nhds_unique ((continuous.tendsto P).comp whole) (lim.comp strict.tendsto_atTop)⟩
  · rintro ⟨P,good,rfl⟩
    obtain ⟨L,gap,lim⟩ := attained K esc u z nu good
    exact ⟨L,gap,(continuous.tendsto P).comp (tendsto_pi_nhds.mpr lim)⟩

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.continuous_test
