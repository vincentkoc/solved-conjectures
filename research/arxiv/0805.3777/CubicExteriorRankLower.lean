import CubicExteriorMultiplication
import CubicTensorKoszulRank

/-! The nonzero socle slices and the full-rank residual force eight summands. -/

set_option pp.fullNames true

namespace Arxiv.«0805.3777».ExteriorRank

theorem pad {I J K : Type*} {T : I → J → K → ℂ} {r s : ℕ}
    (h : Presented T r) (hrs : r ≤ s) : Presented T s := by
  induction hrs with
  | refl => exact h
  | step _ ih =>
    obtain ⟨a,b,c,he⟩ := ih
    refine ⟨Fin.cases (fun _ => 0) a,Fin.cases (fun _ => 0) b,
      Fin.cases (fun _ => 0) c,fun i j k => ?_⟩
    simpa [Fin.sum_univ_succ] using he i j k

theorem exterior_lower {r : ℕ} (h : Presented exterior r) : 8 ≤ r := by
  by_contra! hr
  have h₇ : Presented exterior (4+3) := pad h (by omega)
  obtain ⟨a,b,c,d,e,f,g,H⟩ := three_substitutions h₇
  have h₈ := flatten_bound H
  rw [residual_rank] at h₈
  omega

#print axioms Arxiv.«0805.3777».ExteriorRank.exterior_lower

end Arxiv.«0805.3777».ExteriorRank
