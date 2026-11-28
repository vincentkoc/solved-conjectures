import Erdos478DeficitPowerIntervals
import Erdos478PolynomialPrimeCount

/-! # Removing sparse exceptional primes from splitting-prime power intervals -/
namespace Erdos478.PrimeSpacing
open Filter Finset Real PowerIntervals
open scoped Classical
noncomputable section

/-- Every prime property with power-interval counts of every exponent below one
retains that strength after excluding two collisions at the specified power scales. -/
theorem discard_clusters (W : ℕ → Prop)
    (many : ∀ r : ℝ, 0<r → r<1 → ∀ᶠ X : ℕ in atTop, (X:ℝ)^r≤(witnesses W r X).card)
    {a b α : ℝ} (ha : 0≤a) (hb : 0≤b) (pos : 0<4*a+b) (small : 4*a+b<1)
    (A B : ℕ) (hα : 0<α) (hα' : α<1) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^α ≤ (witnesses (fun p =>
      W p ∧ ¬Cluster p (powerCut A a p) (powerCut B b p)) α X).card := by
  let d := 4*a+b
  let s := max α d
  let r := (s+1)/2
  let C := 1+2*((B:ℝ)+1)*(A:ℝ)^4/d
  have hs : s<1 := max_lt hα' small
  have sr : s<r := by dsimp [r];linarith
  have ar : α<r := (le_max_left ..).trans_lt sr
  have r1 : r<1 := by dsimp [r];linarith
  have grow := ((tendsto_rpow_atTop (sub_pos.mpr sr)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (1+C)
  filter_upwards [grow,many r (hα.trans ar) r1,eventually_ge_atTop (A+B+2)] with X grew old cut
  have x1 : (1:ℝ)≤X := by exact_mod_cast (by omega : 1≤X)
  have x0 : (0:ℝ)<X := by linarith
  let E := exceptional X (powerCut A a) (powerCut B b)
  let G := witnesses (fun p => W p ∧ ¬Cluster p (powerCut A a p) (powerCut B b p)) α X
  have good_mem (p : ℕ) : p∈G ↔ p∈Nat.primesLE X ∧ (X:ℝ)^α<p ∧ W p ∧
      ¬Cluster p (powerCut A a p) (powerCut B b p) := by simp only [G,witnesses,mem_filter]
  have cover : witnesses W r X ⊆ G ∪ E := by
    intro p hp
    obtain ⟨hin,above,hw⟩ := mem_filter.mp hp
    by_cases h : Cluster p (powerCut A a p) (powerCut B b p)
    · exact mem_union_right _ (mem_filter.mpr ⟨hin,h⟩)
    · exact mem_union_left _ ((good_mem p).mpr ⟨hin,
        (rpow_le_rpow_of_exponent_le x1 ar.le).trans_lt above,hw,h⟩)
  have sum : ((witnesses W r X).card:ℝ)≤G.card+E.card := by
    exact_mod_cast (card_le_card cover).trans (card_union_le ..)
  have bad : (E.card:ℝ)≤C*(X:ℝ)^d := polynomial_count ha hb small pos A B cut
  have c0 : 0≤C := by dsimp [C,d];positivity
  have compare := mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le x1 (le_max_right α d)) c0
  have low := rpow_le_rpow_of_exponent_le x1 (le_max_left α d)
  have room : (1+C)*(X:ℝ)^s≤(X:ℝ)^r := by
    rw [show r=(r-s)+s by ring,Real.rpow_add x0]
    exact mul_le_mul_of_nonneg_right grew (Real.rpow_nonneg x0.le s)
  change (X:ℝ)^α≤(G.card:ℝ)
  linarith only [room,compare,low,bad,old,sum]

#print axioms discard_clusters
end
end Erdos478.PrimeSpacing
