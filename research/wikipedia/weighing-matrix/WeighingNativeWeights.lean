import WeighingDyadicFamilies

/-! Weights on every multiple of a feasible order and the finite coin bound. -/

set_option pp.fullNames true

open Matrix
namespace WeighingMatrix.DyadicFamilies

def Feasible (n w : ℕ) := ∃ A, IsWeighingMatrix (n:=n) w A

theorem sum_orders {a b w : ℕ} (ha : Feasible a w) (hb : Feasible b w) : Feasible (a+b) w := by
  obtain ⟨A,ea,ga⟩ := ha
  obtain ⟨B,eb,gb⟩ := hb
  let M := fromBlocks A (0 : Matrix (Fin a) (Fin b) ℤ) 0 B
  have hm : Weighs w M := by
    refine ⟨?_,?_⟩
    · rintro (i|i) (j|j)
      · exact ea i j
      · simp [M]
      · simp [M]
      · exact eb i j
    · simpa [M,fromBlocks_transpose,fromBlocks_multiply,ga,gb] using
        (fromBlocks_smul (w:ℤ) (1 : Matrix (Fin a) (Fin a) ℤ) (0 : Matrix (Fin a) (Fin b) ℤ)
          (0 : Matrix (Fin b) (Fin a) ℤ) (1 : Matrix (Fin b) (Fin b) ℤ)).symm
  exact ⟨_,reindex_weight finSumFinEquiv.symm hm⟩

theorem multiple_orders {n w : ℕ} (hn : Feasible n w) (t : ℕ) : Feasible (t*n) w := by
  induction t with
  | zero =>
    rw [Nat.zero_mul]
    refine ⟨0,?_,?_⟩
    · intro i;exact Fin.elim0 i
    · exact Subsingleton.elim _ _
  | succ t ih => simpa only [Nat.succ_mul] using sum_orders ih hn

theorem weights_at_divisible_orders {n k w : ℕ} (dv : 2^k ∣ n) (hw : w≤2^k) :
    ∃ A, IsWeighingMatrix (n:=n) w A := by
  obtain ⟨t,rfl⟩ := dv
  change Feasible (2^k*t) w
  simpa only [Nat.mul_comm t] using multiple_orders (dyadic_all_weights k w hw) t

theorem coprime_orders {d t w m : ℕ} (cop : d.Coprime t)
    (hd : Feasible (4*d) w) (ht : Feasible (4*t) w) (cut : (d-1)*(t-1) ≤ m) :
    Feasible (4*m) w := by
  obtain ⟨x,y,eq⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le d t m (by simp [cop.gcd_eq_one]) cut
  convert sum_orders (multiple_orders hd x) (multiple_orders ht y) using 1
  nlinarith

theorem canonical_iff :
    (type_of% @WeighingMatrix.weighing_matrix_conjecture) ↔
      ∀ m w : ℕ, 1 ≤ m → w≤4*m → (∀ k : ℕ, 2^k∣4*m → 2^k < w) → Feasible (4*m) w := by
  constructor
  · intro H m w hm hw _
    exact H m w hm hw
  · intro H m w hm hw
    by_cases bad : ∀ k : ℕ, 2^k∣4*m → 2^k < w
    · exact H m w hm hw bad
    · push Not at bad
      obtain ⟨k,dv,le⟩ := bad
      exact weights_at_divisible_orders dv le

#print axioms WeighingMatrix.DyadicFamilies.sum_orders
#print axioms WeighingMatrix.DyadicFamilies.multiple_orders
#print axioms WeighingMatrix.DyadicFamilies.weights_at_divisible_orders
#print axioms WeighingMatrix.DyadicFamilies.coprime_orders
#print axioms WeighingMatrix.DyadicFamilies.canonical_iff
end WeighingMatrix.DyadicFamilies
