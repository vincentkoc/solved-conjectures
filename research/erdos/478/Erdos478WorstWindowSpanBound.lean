import Erdos478WorstCollisionMass

/-! The collision-mass bound controls the largest relative loss of image size. -/
namespace Erdos478.MaximalWindows
noncomputable section

theorem maximal_span_bound {p B r : ℕ} (prime : p.Prime) (rp : 0<r) :
    maximalLoss p B≤2/(r:ℝ)+B/(r:ℝ)^2+spanMass p B r :=
  (loss_le_collision_max p B).trans (energy_max_bound prime rp)

#print axioms maximal_span_bound
end
end Erdos478.MaximalWindows