import Green51TripleCubicWordMeasures
import Green51TripleCubicRelationCap

/-! # nonvertical displacement frequencies in the three actual graph sumsets -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51CubicRelationRanks Green51QuarticGraphs Green51TwistedGraphs
open scoped Classical Topology BigOperators

namespace Green51TripleCubicSpectra

variable (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,Fintype (K n)] [∀ n,CharP (K n) 2]
  [∀ n,Algebra F (K n)] [∀ n,DecidableEq (K n)]

noncomputable def observed {E : Type*} [Field E] [Fintype E] [CharP E 2] [Algebra F E] [DecidableEq E]
    (u : E) (z : Fin 3 → E) (L : E →ₗ[F] (Fin 3 → E)) (w : Fin 3 → F) : ℝ :=
  frequency (fun i => shear u (coord L i) (z i)) w

theorem original_words (u : ∀ n,K n) (z : ∀ n,Fin 3 → K n) (nu : ∀ n,u n≠0)
    (L : ∀ n,K n →ₗ[F] (Fin 3 → K n)) (a b c R m : ℕ → ℕ)
    (dim : ∀ n,Module.finrank F (K n)=m n) (r : ∀ n,PairRanks (L n) (a n) (b n) (c n))
    (caps : ∀ n,a n ≤ R n ∧ b n ≤ R n ∧ c n ≤ R n)
    (gap : Tendsto (fun n => m n-R n*8) atTop atTop) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop,∀ w : Fin 3 → F,|observed (u n) (z n) (L n) w-law (a n) (b n) (c n) w| < ε := by
  have all := original_patterns (Fin 3) K (fun n _ => u n) z L R m dim (fun n _ => nu n)
    (fun n => rank_cap (u n) (nu n) (r n) (caps n).1 (caps n).2.1 (caps n).2.2) gap pos
  filter_upwards [all] with n hn w
  simpa only [observed,word_model (u n) (nu n) (r n)] using hn w

theorem model_error (u : ∀ n,K n) (z : ∀ n,Fin 3 → K n) (nu : ∀ n,u n≠0)
    (L : ∀ n,K n →ₗ[F] (Fin 3 → K n)) (a b c R m : ℕ → ℕ)
    (dim : ∀ n,Module.finrank F (K n)=m n) (r : ∀ n,PairRanks (L n) (a n) (b n) (c n))
    (caps : ∀ n,a n ≤ R n ∧ b n ≤ R n ∧ c n ≤ R n)
    (gap : Tendsto (fun n => m n-R n*8) atTop atTop) (w : Fin 3 → F) :
    Tendsto (fun n => observed (u n) (z n) (L n) w-law (a n) (b n) (c n) w) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε pos
  filter_upwards [original_words K u z nu L a b c R m dim r caps gap pos] with n hn
  simpa only [Real.dist_eq,sub_zero] using hn w

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.original_words
#print axioms Green51TripleCubicSpectra.model_error
