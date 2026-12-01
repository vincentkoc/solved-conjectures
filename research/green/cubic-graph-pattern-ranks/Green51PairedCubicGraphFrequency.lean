import Green51PairedCubicOmissionProfile

/-! # the joint omission frequency from the image of the relative shear -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51QuarticGraphs Green51TwistedGraphs
open scoped Classical BigOperators Topology

namespace Green51CubicRelationRanks

theorem pair_respects {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K] (u : K) (nu : u≠0)
    (L : K →ₗ[F] (Fin 2 → K)) (R : ℕ) (cap : orderOfImage (fun _ : Fin 2 => u) L univ ≤ 2^R) :
    respects (fun _ : Fin 2 => u) L R := by
  intro S rel
  have cases : ∀ S : Finset (Fin 2),S=∅ ∨ S={0} ∨ S={1} ∨ S=univ := by decide
  rcases cases S with rfl|rfl|rfl|rfl
  · simpa [Finset.image_const Finset.univ_nonempty] using (Nat.one_le_two_pow (n := R))
  · exact False.elim ((inv_ne_zero nu) (by simpa only [sum_singleton] using rel))
  · exact False.elim ((inv_ne_zero nu) (by simpa only [sum_singleton] using rel))
  · exact cap

theorem paired_omissions (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,Fintype (K n)] [∀ n,CharP (K n) 2]
    [∀ n,Algebra F (K n)] [∀ n,DecidableEq (K n)] (u : ∀ n,K n) (nu : ∀ n,u n≠0)
    (L : ∀ n,K n →ₗ[F] (Fin 2 → K n)) (z : ∀ n,Fin 2 → K n) (R m : ℕ → ℕ)
    (dim : ∀ n,Module.finrank F (K n)=m n) (cap : ∀ n,orderOfImage (fun _ : Fin 2 => u n) (L n) univ ≤ 2^(R n))
    (gap : Tendsto (fun n => m n-R n*8) atTop atTop) :
    Tendsto (fun n => frequency (fun i => shear (u n) (coord (L n) i) (z n i)) 0 -
      (1+1/(orderOfImage (fun _ : Fin 2 => u n) (L n) univ:ℝ))/4) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε pos
  filter_upwards [original_patterns (Fin 2) K (fun n _ => u n) z L R m dim (fun n _ => nu n)
    (fun n => pair_respects (u n) (nu n) (L n) (R n) (cap n)) gap pos] with n hn
  have h := hn (0 : Fin 2 → F)
  rw [pair_model (u n) (nu n)] at h
  simpa only [Real.dist_eq,sub_zero,Pi.zero_apply,add_zero,Green51FibreBalance.sign_zero,Int.cast_one] using h

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.pair_respects
#print axioms Green51CubicRelationRanks.paired_omissions
