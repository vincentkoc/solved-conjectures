import Erdos478MovingSpanEnvelope

/-! An envelope for arbitrary height budgets whose asymptotic restriction is imposed only at primes. -/
namespace Erdos478.AnchoredMass
open Finset Real Filter Topology MaximalWindows
open scoped Classical
noncomputable section

def ShortAtPrimes (T : ℕ→ℕ) (s : ℕ→ℝ) :=
  ∀ ε : ℝ,0<ε → ∀ᶠ p : ℕ in atTop,p.Prime → (T p:ℝ)≤ε*s p

def highBudget (T : ℕ→ℕ) (X : ℕ) := (highPrimes X).sup T

theorem high_le_budget (T : ℕ→ℕ) {p X : ℕ} (hp : p∈Nat.primesLE X) (hi : sqrt (X:ℝ)≤p) :
    T p≤highBudget T X := Finset.le_sup (s:=highPrimes X) (mem_filter.mpr ⟨hp,hi⟩)

theorem high_budget_small {T : ℕ→ℕ} {s : ℕ→ℝ} (short : ShortAtPrimes T s)
    (pos : ∀ᶠ X in atTop,0<s X)
    (compare : ∀ᶠ X : ℕ in atTop,∀ p∈highPrimes X,s p≤2*s X) :
    Tendsto (fun X : ℕ => (highBudget T X:ℝ)/s X) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨N,hN⟩ := eventually_atTop.mp (short (ε/4) (by positivity))
  filter_upwards [eventually_ge_atTop (N^2),pos,compare] with X hx sx comp
  have root : (N:ℝ)≤sqrt X := (le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr (by exact_mod_cast hx)
  have raw : highBudget T X≤⌊ε/2*s X⌋₊ := by
    apply Finset.sup_le
    intro p hp
    obtain ⟨mem,hi⟩ := mem_filter.mp hp
    have n : N≤p := by exact_mod_cast root.trans hi
    have val := hN p n (Nat.mem_primesLE.mp mem).2
    have frame := mul_le_mul_of_nonneg_left (comp p hp) (show 0≤ε/4 by positivity)
    exact Nat.le_floor (by linarith only [val,frame])
  have bound := (Nat.cast_le.mpr raw : (highBudget T X:ℝ)≤(⌊ε/2*s X⌋₊:ℝ)).trans
    (Nat.floor_le (mul_nonneg (by positivity) sx.le))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) sx.le)]
  exact ((div_le_iff₀ sx).mpr bound).trans_lt (half_lt_self ep)

theorem coarse_prime_budget {T : ℕ→ℕ} {s : ℕ→ℝ} (short : ShortAtPrimes T s)
    (root : ∀ᶠ n : ℕ in atTop,s n≤sqrt n) : ∃ C : ℕ,∀ p : ℕ,p.Prime → (T p:ℝ)≤C+sqrt p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((short 1 (by norm_num)).and root)
  let C := (range N).sup T
  refine ⟨C,fun p hp => ?_⟩
  by_cases hi : N≤p
  · have val := (hN p hi).1 hp
    linarith only [val,(hN p hi).2,Nat.cast_nonneg (α:=ℝ) C]
  · have h : (T p:ℝ)≤C := Nat.cast_le.mpr (Finset.le_sup (mem_range.mpr (lt_of_not_ge hi)))
    linarith only [h,sqrt_nonneg (p:ℝ)]

#print axioms ShortAtPrimes
#print axioms highBudget
#print axioms high_le_budget
#print axioms high_budget_small
#print axioms coarse_prime_budget
end
end Erdos478.AnchoredMass
