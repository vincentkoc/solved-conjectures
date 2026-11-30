import Green51DyadicUniversalBounds
import Green51CriticalSliceExamples
import Green51InducedUniversalityExponent

/-! # Every graph on a sixth of the dimension at the rounded square-root size -/

open scoped Pointwise

open Filter Topology Real Green51SlicePoissonHistogram
namespace Green51InducedSumsetUniversality
open scoped Classical

theorem dyadic_universality (c j : ℕ) (pc : 0<c)
    (lo : (1/2:ℝ)≤(c:ℝ)^2/(2*2^j)) (hi : (c:ℝ)^2/(2*2^j)≤1) :
    Tendsto (fun k : ℕ => ((universal_failures (2*k+j) (c*2^k) ((2*k+j)/6)).card:ℝ)/
      ((2^(2*k+j)).choose (c*2^k):ℝ)) atTop (𝓝 0) := by
  have grow : Tendsto (fun k : ℕ => 2^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  apply one_sixth _ _ (tendsto_atTop_mono (fun k => show k≤2*k+j by omega) tendsto_id)
    (tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left _ pc) grow) ?_ lo hi ?_
  · filter_upwards [(tendsto_atTop.mp grow) c] with k hk
    have eq : 2^(2*k+j)=2^k*(2^k*2^j) := by rw [show 2*k=k+k by omega,pow_add,pow_add];ring
    rw [eq,mul_comm c]
    exact Nat.mul_le_mul_left _ (hk.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  · exact tendsto_const_nhds.congr fun k => (dyadic_parameter c j k).symm

theorem even_universal : Tendsto (fun k : ℕ =>
    ((universal_failures (2*k) (2^k) ((2*k)/6)).card:ℝ)/((2^(2*k)).choose (2^k):ℝ)) atTop (𝓝 0) := by
  simpa using dyadic_universality 1 0 (by decide) (by norm_num) (by norm_num)

theorem odd_universal : Tendsto (fun k : ℕ =>
    ((universal_failures (2*k+1) (2*2^k) ((2*k+1)/6)).card:ℝ)/
      ((2^(2*k+1)).choose (2*2^k):ℝ)) atTop (𝓝 0) := by
  simpa using dyadic_universality 2 1 (by decide) (by norm_num) (by norm_num)

theorem all_dimensions : Tendsto (fun n : ℕ =>
    ((universal_failures n (2^((n+1)/2)) (n/6)).card:ℝ)/
      ((2^n).choose (2^((n+1)/2)):ℝ)) atTop (𝓝 0) := by
  let rate (n s m : ℕ) : ℝ := ((universal_failures n s m).card:ℝ)/((2^n).choose s:ℝ)
  change Tendsto (fun n : ℕ => rate n (2^((n+1)/2)) (n/6)) atTop (𝓝 0)
  apply Metric.tendsto_atTop.mpr
  intro ε ep
  obtain ⟨a,ha⟩ := Metric.tendsto_atTop.mp even_universal ε ep
  obtain ⟨b,hb⟩ := Metric.tendsto_atTop.mp odd_universal ε ep
  refine ⟨2*(max a b+1),?_⟩
  intro n large
  have ab : a≤ max a b := le_max_left ..
  have bb : b≤ max a b := le_max_right ..
  by_cases p : n%2=0
  · have hit := ha (n/2) (by omega)
    have aeq : 2*(n/2)=n := by omega
    have beq : (n+1)/2=n/2 := by omega
    change dist (rate (2*(n/2)) (2^(n/2)) ((2*(n/2))/6)) 0<ε at hit
    simpa only [aeq,beq] using hit
  · have hit := hb (n/2) (by omega)
    have aeq : 2*(n/2)+1=n := by omega
    have beq : 2^((n+1)/2)=2*2^(n/2) := by rw [show (n+1)/2=n/2+1 by omega,pow_succ];omega
    change dist (rate (2*(n/2)+1) (2*2^(n/2)) ((2*(n/2)+1)/6)) 0<ε at hit
    simpa only [aeq,beq] using hit

end Green51InducedSumsetUniversality

#print axioms Green51InducedSumsetUniversality.dyadic_universality
#print axioms Green51InducedSumsetUniversality.even_universal
#print axioms Green51InducedSumsetUniversality.odd_universal
#print axioms Green51InducedSumsetUniversality.all_dimensions
