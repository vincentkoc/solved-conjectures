import Erdos478EndpointDyadicGrid
import Erdos478JointSpacingDensity

/-! A weighted prime-count estimate uniform over all dyadic endpoint boxes. -/
namespace Erdos478.EndpointSpacing
open Real Finset PrimeSpacing
open scoped Classical
noncomputable section

def GridGood (c : ℝ) (p : ℕ) := gridMass p p*p≤(log p)^c

def exceptions (c : ℝ) (X : ℕ) := (Nat.primesLE X).filter fun p => ¬GridGood c p

def cost (c : ℝ) (X : ℕ) := (216/(log 2)^2)*X*(log X)^3/(log X/2)^c

theorem exception_count {X : ℕ} (hx : 2≤X) {c : ℝ} (hc : 0≤c) :
    ((exceptions c X).card:ℝ)*log X≤(sqrt X+1)*log X+2*cost c X := by
  apply count_from_high (by omega)
  let L := log (sqrt (X:ℝ))
  let P := (exceptions c X).filter fun p : ℕ => sqrt (X:ℝ)≤(p:ℝ)
  have x : (1:ℝ)<X := by exact_mod_cast (by omega : 1<X)
  have lx : 0<L := by dsimp [L];rw [log_sqrt (Nat.cast_nonneg X)];exact half_pos (log_pos x)
  have per (p : ℕ) (hp : p∈P) : L^c/X*L≤gridMass p X*log p := by
    obtain ⟨hm,hi⟩ := mem_filter.mp hp
    obtain ⟨pm,bad⟩ := mem_filter.mp hm
    have px := (Nat.mem_primesLE.mp pm).1
    have ll : L≤log p := log_le_log (sqrt_pos.mpr (by linarith)) hi
    have lower := Real.rpow_le_rpow lx.le ll hc
    have upper : gridMass p p*p≤gridMass p X*X :=
      mul_le_mul (gridMass_mono p px) (by exact_mod_cast px) (Nat.cast_nonneg _) (gridMass_nonneg p X)
    have large : (log (p:ℝ))^c≤gridMass p p*p := (lt_of_not_ge bad).le
    exact mul_le_mul ((div_le_iff₀ (by linarith : (0:ℝ)<X)).mpr (lower.trans (large.trans upper)))
      ll lx.le (gridMass_nonneg p X)
  have h := (sum_le_sum per).trans (grid_budget P hx)
  rw [sum_const,nsmul_eq_mul] at h
  change (P.card:ℝ)*L≤cost c X
  have eq : log (X:ℝ)/2=L := (log_sqrt (Nat.cast_nonneg X)).symm
  rw [cost,eq,le_div_iff₀ (Real.rpow_pos_of_pos lx _)]
  rw [div_mul_eq_mul_div] at h
  have m := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg X)
  have nz : (X:ℝ)≠0 := by linarith
  calc
    _ = ((P.card:ℝ)*(L^c*L/X))*X := by field_simp [nz]
    _ ≤ _ := m.trans_eq (by ring)

#print axioms exception_count
end
end Erdos478.EndpointSpacing
