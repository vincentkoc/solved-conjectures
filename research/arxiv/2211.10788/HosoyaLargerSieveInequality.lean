import HosoyaResidueCollisionCount

/-! Gallagher's larger sieve in a form uniform over translates of a finite interval. -/
namespace Arxiv.«2211.10788».HosoyaLargerSieve
open Finset Real
open scoped Classical
noncomputable section

def testMass (c : ℕ → ℕ) (Q : ℕ) : ℝ := ∑ p∈Q.primesLE,log p/c p
def primeLogSum (Q : ℕ) : ℝ := ∑ p∈Q.primesLE,log p

theorem larger_inequality {X Q : ℕ} (S : Finset ℕ) (inside : S⊆range X) (c : ℕ → ℕ)
    (positive : ∀ p∈Q.primesLE,0<c p) (capacity : ∀ p∈Q.primesLE,residueCount S p≤c p) :
    (S.card:ℝ)^2*testMass c Q ≤ (S.card:ℝ)^2*log X+S.card*primeLogSum Q := by
  have collision_nonneg (p : ℕ) : 0≤collisions S p :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold matched;split <;> norm_num
  have localBound (p : ℕ) (hp : p∈Q.primesLE) :
      (S.card:ℝ)^2*(log p/c p)≤collisions S p*log p := by
    have h := (collision_lower S p).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (capacity p hp)) (collision_nonneg p))
    have pos : (0:ℝ)<c p := by exact_mod_cast positive p hp
    have le : (S.card:ℝ)^2/c p≤collisions S p := (div_le_iff₀ pos).mpr (by simpa only [mul_comm (collisions S p)] using h)
    calc
      _ = ((S.card:ℝ)^2/c p)*log p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right le (log_natCast_nonneg _)
  calc
    _ = ∑ p∈Q.primesLE,(S.card:ℝ)^2*(log p/c p) := by simp only [testMass,mul_sum]
    _ ≤ ∑ p∈Q.primesLE,collisions S p*log p := sum_le_sum localBound
    _ = ∑ u∈S,∑ v∈S,∑ p∈Q.primesLE,matched p u v*log p := by
      simp only [collisions,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_comm
    _ ≤ ∑ u∈S,∑ v∈S,(log X+if u=v then primeLogSum Q else 0) :=
      sum_le_sum fun u hu => sum_le_sum fun v hv => pair_weight (mem_range.mp (inside hu)) (mem_range.mp (inside hv))
    _ = _ := by
      have row (u : ℕ) (hu : u∈S) : (∑ v∈S,(log X+if u=v then primeLogSum Q else 0))=
          S.card*log X+primeLogSum Q := by simp [sum_add_distrib,hu]
      rw [sum_congr rfl row,sum_const,nsmul_eq_mul]
      ring

theorem primeLogSum_bound (Q : ℕ) : primeLogSum Q ≤ (Q+1:ℕ)*log Q := by
  have h : Q.primesLE⊆range (Q+1) := fun _ hp => mem_range.mpr (by have := (Nat.mem_primesLE.mp hp).1;omega)
  calc
    _ ≤ ∑ _p∈Q.primesLE,log Q := sum_le_sum fun p hp =>
      log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos) (by exact_mod_cast (Nat.mem_primesLE.mp hp).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card h).trans_eq (card_range _))) (log_natCast_nonneg Q)

#print axioms larger_inequality
end
end Arxiv.«2211.10788».HosoyaLargerSieve
