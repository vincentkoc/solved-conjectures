import FormalConjectures.Wikipedia.HyperperfectNumber

/-! # A divisor bound for the possible prime factors over each fixed cofactor -/

open Finset Nat
open scoped ArithmeticFunction.sigma

namespace HyperperfectNumber.Population

theorem original_type : (type_of% HyperperfectNumber.infinitely_many_hyperperfect_numbers) ↔
    Set.Infinite {n : ℕ | ∃ k ≥ 2, IsHyperperfect k n} := Iff.rfl

def properSum (m : ℕ) := ∑ d ∈ m.properDivisors, d

private theorem sigma_eq (m : ℕ) : σ 1 m = properSum m + m := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  rfl

private theorem proper_pos {m : ℕ} (hm : 1 < m) : 0 < properSum m :=
  Finset.single_le_sum (f:=fun d : ℕ ↦ d) (fun _ _ ↦ Nat.zero_le _)
    (Nat.one_mem_properDivisors_iff_one_lt.mpr hm)

def factorCode (m p : ℕ) := properSum m*p + (σ 1 m - 1)
def cofactorBound (m : ℕ) := m*(σ 1 m - 1) + properSum m

theorem cofactor_divisor {m p k : ℕ} (hm : 1 < m) (hp : p.Prime) (cop : m.Coprime p)
    (hyper : IsHyperperfect k (m*p)) : factorCode m p ∈ (cofactorBound m).divisors := by
  have ps := proper_pos hm
  have sig := sigma_eq m
  have t : σ 1 m - 1 + 1 = σ 1 m := by omega
  have primeSig : σ 1 p = p+1 := by
    rw [ArithmeticFunction.sigma_one_apply, hp.divisors]
    simp [Ne.symm hp.ne_one,Nat.add_comm]
  have global := (sigma_eq (m*p)).symm.trans
    (ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop)
  rw [primeSig] at global
  have proper : properSum (m*p) = factorCode m p + 1 := by
    unfold factorCode
    rw [Nat.mul_add,Nat.mul_one] at global
    rw [sig, Nat.add_mul] at global
    omega
  have eq : m*p = 1 + k*factorCode m p := by
    have h := hyper.2.2
    change m*p = 1+k*(properSum (m*p)-1) at h
    simpa only [proper,Nat.add_sub_cancel] using h
  have cross : m*factorCode m p = properSum m*(k*factorCode m p)+cofactorBound m := by
    calc
      m*factorCode m p = properSum m*(m*p)+m*(σ 1 m - 1) := by unfold factorCode; ring
      _ = properSum m*(1+k*factorCode m p)+m*(σ 1 m-1) := by rw [eq]
      _ = _ := by unfold cofactorBound; ring
  have lhs : factorCode m p ∣ properSum m*(k*factorCode m p) :=
    dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have rhs : factorCode m p ∣ m*factorCode m p := dvd_mul_left _ _
  rw [cross] at rhs
  exact Nat.mem_divisors.mpr ⟨(Nat.dvd_add_iff_right lhs).mpr rhs,
    by unfold cofactorBound; omega⟩

noncomputable def candidatePrimes (m P : ℕ) : Finset ℕ := by
  classical
  exact (range P).filter fun p ↦ p.Prime ∧ m.Coprime p ∧ ∃ k, IsHyperperfect k (m*p)

theorem cofactor_count (m P : ℕ) (hm : 1 < m) :
    (candidatePrimes m P).card ≤ (cofactorBound m).divisors.card := by
  classical
  apply card_le_card_of_injOn (factorCode m)
  · intro p h
    obtain ⟨_,hp,cop,k,hyper⟩ := mem_filter.mp h
    exact cofactor_divisor hm hp cop hyper
  · intro p _ q _ eq
    have pos := proper_pos hm
    apply Nat.eq_of_mul_eq_mul_left pos
    exact Nat.add_right_cancel eq

end HyperperfectNumber.Population

#print axioms HyperperfectNumber.Population.original_type
#print axioms HyperperfectNumber.Population.cofactor_divisor
#print axioms HyperperfectNumber.Population.cofactor_count
