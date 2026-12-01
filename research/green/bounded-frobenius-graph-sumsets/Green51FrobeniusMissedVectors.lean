import Green51FrobeniusNormalizedRows
import Green51OcticMissedRows

/-! # Nonvertical vectors omitted by each Frobenius graph -/

open scoped Pointwise

open Green51QuarticGraphs Green51FibreBalance Green51CubicOmissions Green51TwistedGraphs
open scoped Classical

namespace Green51ReducedTrace

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def graphs (r : ℕ) (u a b : I → K) (c : ℕ → I → K) (z : I → K) (i : I) :=
  shear (u i) (part r (a i) (b i) (fun j => c j i)) (z i)

noncomputable def observation (r : ℕ) (u a b : I → K) (c : ℕ → I → K) (p : K×K) : I → F :=
  series r (fun j => reciprocalMap u (c j)) p.1 + leftMap u b a p.1⁻¹ + rightMap u b a p.2

theorem missed_fibre [Fintype I] (r : ℕ) (u a b : I → K) (c : ℕ → I → K) (z : I → K) {h t : K}
    (nh : h≠0) (odd : Algebra.trace F K 1=1) (zero : observation r u a b c (h,t)=0)
    (avoid : ∀ i,u i=0 → t*h^3≠part r (a i) (b i) (fun j => c j i) h) :
    (h,t*h^3) ∈ missed (graphs r u a b c z) := by
  apply (mem_missed _ _ _).mpr
  refine ⟨nh,fun i => ?_⟩
  by_cases nu : u i = 0
  · rintro ⟨x,hit⟩
    unfold graphs at hit
    rw [nu,degenerate_row] at hit
    exact avoid i nu hit.symm
  · intro hit
    have yes := (shear_hit (u i) (part r (a i) (b i) (fun j => c j i)) (z i) h (t*h^3) nu nh odd).mp hit
    have no := congrFun zero i
    change (series r (fun j => reciprocalMap u (c j)) h+leftMap u b a h⁻¹+rightMap u b a t) i=0 at no
    rw [row_trace r u a b c t i nu nh] at no
    exact zero_ne_one (no.symm.trans yes)

end Green51ReducedTrace

#print axioms Green51ReducedTrace.missed_fibre
