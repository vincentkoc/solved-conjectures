import Green51PopularLinearSpaces
import Mathlib.Topology.Algebra.Order.Floor

/-! # A factorial estimate gives finite codimension at every density coefficient -/

open scoped Pointwise

namespace Green51PopularBlockers

open Filter Real
open scoped Topology

theorem budget_exists (c : ℝ) : ∃ b : ℕ, 0 < b ∧
    (18*log 3*c^2)^b < (b.factorial:ℝ) := by
  have h := (FloorSemiring.tendsto_pow_div_factorial_atTop (18*log 3*c^2)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨b,hb,hq⟩ := ((eventually_ge_atTop 1).and h).exists
  exact ⟨b,hb,(div_lt_one (by positivity : (0:ℝ) < b.factorial)).mp hq⟩

theorem linear_budget {c η : ℝ} {b : ℕ}
    (law : LinearLaw (c+η) b) : LinearPopular c b η := by
  simpa using (linear_transfer (c:=c) law)

theorem all_linear (law : ∀ (d : ℝ) (b : ℕ), 0 < b →
    (18*log 3*d^2)^b < (b.factorial:ℝ) → LinearLaw d b) (c η : ℝ) :
    ∃ b : ℕ, LinearPopular c b η := by
  obtain ⟨b,hb,hq⟩ := budget_exists (c+η)
  exact ⟨b,linear_budget (law _ _ hb hq)⟩

end Green51PopularBlockers

#print axioms Green51PopularBlockers.budget_exists
#print axioms Green51PopularBlockers.linear_budget
#print axioms Green51PopularBlockers.all_linear
