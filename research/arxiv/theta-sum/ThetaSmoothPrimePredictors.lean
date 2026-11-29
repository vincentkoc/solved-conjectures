import ThetaSubcriticalHardyFlips

/-! Predictors whose displacement under the prime involution is uniformly o(1/p). -/
noncomputable section
open Filter Topology
namespace Arxiv.«2501.03234».ThetaSmoothPrimePredictors
open ThetaProfiniteUnits ThetaPrimeCoordinateFlip ThetaHardyPowerFunction

def negligible {E : Type*} [PseudoMetricSpace E] (g : G → E) :=
  ∀ ε : ℝ,0<ε → ∀ᶠ p : ℕ in atTop,∀ hp : p.Prime,∀ x,(p:ℝ)*dist (g (flip hp*x)) (g x)≤ε

theorem compose {E V : Type*} [PseudoMetricSpace E] [PseudoMetricSpace V]
    {g : G → E} (hg : negligible g) {f : E → V} {L : NNReal} (hf : LipschitzWith L f) : negligible (f ∘ g) := by
  intro ε he
  have hL : 0<(L:ℝ)+1 := by positivity
  filter_upwards [hg _ (div_pos he hL)] with p h hp x
  have b := hf.dist_le_mul (g (flip hp*x)) (g x)
  change (p:ℝ)*dist (f (g (flip hp*x))) (f (g x))≤ε
  have m := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) p)
  have s := (le_div_iff₀ hL).mp (h hp x)
  nlinarith only [m,s,mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (dist_nonneg (x:=g (flip hp*x)) (y:=g x))]

def vector {k : ℕ} (D : Fin k → ℝ) (x : G) := fun i => mark (D i) x

theorem finite {k : ℕ} {D : Fin k → ℝ} (hD : ∀ i,0<D i) : negligible (vector D) := by
  intro ε he
  have H := (eventually_all_finset (Finset.univ : Finset (Fin k))).mpr
    (fun i _ => ThetaSubcriticalHardyFlips.negligible (hD i) he)
  filter_upwards [H] with p hp pr x
  have pos : 0<(p:ℝ) := Nat.cast_pos.mpr pr.pos
  rw [mul_comm,← le_div_iff₀ pos,dist_pi_le_iff (div_nonneg he.le pos.le)]
  intro i
  rw [le_div_iff₀ pos,mul_comm,Real.dist_eq]
  exact hp i (Finset.mem_univ _) pr x

#print axioms compose
#print axioms finite
end Arxiv.«2501.03234».ThetaSmoothPrimePredictors
