import WieferichMassLower

/-! Logarithmic moment of the finite Euler product over squarefree divisors. -/
namespace WieferichPrime.BaseDensity
open Finset Real

noncomputable def partition (S : Finset ℕ) := ∏ p ∈ S, (1+(p:ℝ)⁻¹)
noncomputable def reciprocal (T : Finset ℕ) := ∏ p ∈ T, (p:ℝ)⁻¹
noncomputable def logs (T : Finset ℕ) := ∑ p ∈ T, log (p:ℝ)
def divisor (T : Finset ℕ) := ∏ p ∈ T, p

theorem partition_eq (S : Finset ℕ) : partition S = ∑ T ∈ S.powerset, reciprocal T :=
  prod_one_add S

theorem reciprocal_eq (T : Finset ℕ) : reciprocal T = (divisor T:ℝ)⁻¹ := by
  simp [reciprocal,divisor]

theorem logs_eq {T : Finset ℕ} (pr : ∀ p ∈ T, p.Prime) : logs T = log (divisor T:ℝ) := by
  unfold logs divisor
  rw [Nat.cast_prod, Real.log_prod (f := fun p : ℕ => (p : ℝ)) (fun p hp => by exact_mod_cast (pr p hp).ne_zero)]

theorem weighted_log_identity (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) :
    ∑ T ∈ S.powerset, reciprocal T * logs T =
      partition S * ∑ p ∈ S, log (p:ℝ) / (p+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [logs,partition]
  | @insert p S hnot ih =>
    have ht (T : Finset ℕ) (hT : T ∈ S.powerset) : p ∉ T :=
      fun h => hnot (mem_powerset.mp hT h)
    have term (T : Finset ℕ) (hT : T ∈ S.powerset) :
        reciprocal (insert p T)*logs (insert p T) =
          ((p:ℝ)⁻¹*log p)*reciprocal T + (p:ℝ)⁻¹*(reciprocal T*logs T) := by
      simp [reciprocal,logs,ht T hT]
      ring
    have hp := pr p (mem_insert_self p S)
    have ps : ∀ q ∈ S, q.Prime := fun q h => pr q (mem_insert_of_mem h)
    rw [sum_powerset_insert hnot,sum_congr rfl term,sum_add_distrib,←mul_sum,←mul_sum,
      ih ps,←partition_eq,sum_insert hnot]
    have fact : partition (insert p S) = (1+(p:ℝ)⁻¹)*partition S := by simp [partition,hnot]
    rw [fact]
    have pos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    field_simp
    ring

theorem small_divisors_le_harmonic (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) (B : ℕ) :
    ∑ T ∈ S.powerset.filter (fun T => divisor T ≤ B), reciprocal T ≤ (harmonic B:ℝ) := by
  classical
  let D := S.powerset.filter (fun T => divisor T ≤ B)
  have recover {T : Finset ℕ} (h : T ∈ D) : (divisor T).primeFactors = T :=
    Nat.primeFactors_prod (fun p hp => pr p (mem_powerset.mp (mem_filter.mp h).1 hp))
  have inj : (D : Set (Finset ℕ)).InjOn divisor := by
    intro T hT U hU e
    simpa [recover hT,recover hU] using congrArg Nat.primeFactors e
  have ss : D.image divisor ⊆ Icc 1 B := by
    intro n hn
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hn
    have h := (mem_filter.mp hT)
    have pos : 0 < divisor T := prod_pos (fun p hp => (pr p (mem_powerset.mp h.1 hp)).pos)
    exact mem_Icc.mpr ⟨pos,h.2⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => (n:ℝ)⁻¹) ss (by intros; positivity)
  rw [sum_image inj] at bound
  simpa only [reciprocal_eq,D,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using bound

#print axioms WieferichPrime.BaseDensity.weighted_log_identity
#print axioms WieferichPrime.BaseDensity.small_divisors_le_harmonic
end WieferichPrime.BaseDensity
