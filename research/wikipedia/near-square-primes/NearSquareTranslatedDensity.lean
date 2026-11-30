import NearSquareMovingPrimitiveFactors

/-! Prefix density controls every window whose translate is at most a fixed multiple of its length. -/
namespace PrimesAndPerfectSquares.PrimitiveFactors
open Finset Filter Real
open scoped Topology

theorem density_in_windows (P : ℕ → Prop) [DecidablePred P] {d : ℝ}
    (density : Tendsto (fun N : ℕ => (Nat.count P N:ℝ)/N) atTop (𝓝 d))
    (D : ℕ) {b : ℝ} (lt : b<d) :
    ∀ᶠ N : ℕ in atTop, ∀ A ≤ D*N, b*N < (Nat.count (fun i => P (A+i)) N:ℝ) := by
  let ε := (d-b)/(4*((D:ℝ)+1))
  have ep : 0<ε := div_pos (sub_pos.mpr lt) (by positivity)
  have both := ((tendsto_order.mp density).1 (d-ε) (by linarith)).and
    ((tendsto_order.mp density).2 (d+ε) (by linarith))
  obtain ⟨K,hK⟩ := eventually_atTop.mp both
  let C := (|d|+2)*(K+1)
  have bounds (k : ℕ) : |(Nat.count P k:ℝ)-d*k| ≤ ε*k+C := by
    have cp : 0≤C := by dsimp [C]; positivity
    by_cases big : max K 1 ≤ k
    · have pos : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
      obtain ⟨lo,hi⟩ := hK k (by omega)
      have lo' := (lt_div_iff₀ pos).mp lo
      have hi' := (div_lt_iff₀ pos).mp hi
      rw [abs_le]
      constructor <;> linarith
    · have kbound : (k:ℝ) ≤ (K:ℝ)+1 := by exact_mod_cast (show k≤K+1 by omega)
      have count : (Nat.count P k:ℝ) ≤ k := by exact_mod_cast (show Nat.count P k ≤ k from Nat.count_le P)
      have dp : d≤|d| := le_abs_self d
      have dm : -d≤|d| := neg_le_abs d
      have kk := mul_le_mul_of_nonneg_left kbound ((abs_nonneg d))
      have dn := mul_le_mul_of_nonneg_right dm (Nat.cast_nonneg k : 0≤(k:ℝ))
      have up := mul_le_mul_of_nonneg_right dp (Nat.cast_nonneg k : 0≤(k:ℝ))
      dsimp [C]
      rw [abs_le]
      constructor <;> nlinarith [show (0:ℝ)≤Nat.count P k by positivity,mul_nonneg ep.le (Nat.cast_nonneg k : 0≤(k:ℝ))]
  have margin : 0 < d-b-ε*(2*(D:ℝ)+1) := by
    have mult : ε*(4*((D:ℝ)+1))=d-b := by dsimp [ε]; field_simp
    linarith [show 0 ≤ ε*(D:ℝ) by positivity]
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (2*C/(d-b-ε*(2*(D:ℝ)+1)))] with N h
  intro A bound
  have e1 := (abs_le.mp (bounds (A+N))).1
  have e2 := (abs_le.mp (bounds A)).2
  have sums := Nat.count_add (p:=P) A N
  have sumR : (Nat.count P (A+N):ℝ)=Nat.count P A+(Nat.count (fun i => P (A+i)) N:ℝ) := by exact_mod_cast sums
  have bb : (A:ℝ) ≤ D*N := by exact_mod_cast bound
  have cc := mul_le_mul_of_nonneg_left bb ep.le
  have hh := (div_lt_iff₀ margin).mp h
  push_cast at e1
  nlinarith only [cc,hh,e1,e2,sumR]

#print axioms PrimesAndPerfectSquares.PrimitiveFactors.density_in_windows

end PrimesAndPerfectSquares.PrimitiveFactors
