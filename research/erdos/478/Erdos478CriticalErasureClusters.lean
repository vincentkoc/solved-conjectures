import Erdos478JointSpacingDensity

/-! A finite counting bound for pairs of short factorial collisions whose starts
come within a fixed multiple of the critical distance p / log p. -/
namespace Erdos478.CriticalErasures
open Finset Real Filter Topology PrimeSpacing
open scoped Classical
noncomputable section

def width (δ : ℝ) (p : ℕ) := ⌊δ*(p:ℝ)/log p⌋₊
def clumped (K : ℕ) (δ : ℝ) (p : ℕ) := Cluster p K (width δ p+K)

theorem count_clumped (K X : ℕ) (hx : 1<X) {δ : ℝ} (hδ : 0≤δ) :
    (((Nat.primesLE X).filter (clumped K δ)).card:ℝ)*log X ≤
      (sqrt X+1)*log X + 2*budget K (⌊2*δ*(X:ℝ)/log X⌋₊+K) := by
  let E := (Nat.primesLE X).filter (clumped K δ)
  let U := E.filter fun p : ℕ => sqrt (X:ℝ)≤p
  let M := ⌊2*δ*(X:ℝ)/log X⌋₊+K
  have x : (1:ℝ)<X := by exact_mod_cast hx
  have pos : 0<(X:ℝ) := by linarith
  have ll := log_pos x
  have facts (p : ℕ) (hp : p∈U) : p.Prime ∧ Cluster p K M := by
    obtain ⟨he,high⟩ := mem_filter.mp hp
    obtain ⟨hpr,cluster⟩ := mem_filter.mp he
    obtain ⟨px,pr⟩ := Nat.mem_primesLE.mp hpr
    have logs := Real.log_le_log (sqrt_pos.mpr pos) high
    rw [log_sqrt pos.le] at logs
    have numerator : δ*(p:ℝ)≤δ*X := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr px) hδ
    have rat : δ*(p:ℝ)/log p≤2*δ*X/log X := by
      calc
        _≤δ*X/(log X/2) := div_le_div₀ (by positivity) numerator (by linarith) logs
        _=_ := by ring
    exact ⟨pr,cluster_mono le_rfl (Nat.add_le_add_right (Nat.floor_mono rat) K) cluster⟩
  apply count_from_high hx E
  have bound := weighted_budget U facts
  have low := sum_le_sum (fun p (hp : p∈U) =>
    Real.log_le_log (sqrt_pos.mpr pos) (mem_filter.mp hp).2)
  rw [sum_const,nsmul_eq_mul] at low
  exact low.trans bound

#print axioms count_clumped
end
end Erdos478.CriticalErasures
