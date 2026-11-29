import HosoyaPolynomialFactorBudgets
import HosoyaUnitRadical

/-! Bounded prime multiplicity limits the valuation contributed by powers
of the parameter, even on classes where the parameter is a nonunit. -/
namespace Arxiv.«2211.10788».FactorBudget
open Polynomial ArithmeticFunction PrimeFibre
open scoped ArithmeticFunction.Omega

theorem cancel_bounded_powers {m n v k j e : ℕ} (mp : 0<m) (budget : Nat.IsAlmostPrime k n)
    (ep : 0<e) (hit : m^(j*k+e) ∣ n^j*v^e) : m ∣ v := by
  by_cases vz : v=0
  · simp [vz]
  apply (Nat.factorization_le_iff_dvd mp.ne' vz).mp
  intro p
  by_cases zero : m.factorization p=0
  · simp [zero]
  have pos : 0<m.factorization p := Nat.pos_of_ne_zero zero
  have bn : n.factorization p ≤ k := by
    rw [←budget.2,cardFactors_apply,←Nat.primeFactorsList_count_eq]
    exact List.count_le_length
  have raw := (Nat.factorization_le_iff_dvd (pow_ne_zero _ mp.ne')
    (Nat.mul_ne_zero (pow_ne_zero _ budget.1) (pow_ne_zero _ vz))).mpr hit p
  simp only [Nat.factorization_mul (pow_ne_zero j budget.1) (pow_ne_zero e vz),
    Nat.factorization_pow,Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul,Nat.add_mul] at raw
  have cover := (Nat.mul_le_mul_left j bn).trans (Nat.le_mul_of_pos_right (j*k) pos)
  exact Nat.le_of_mul_le_mul_left (by omega : e*m.factorization p ≤ e*v.factorization p) ep

theorem cofinal_radical {f g : ℤ[X]} (h : UnitReduction f g) (k : ℕ) :
    cofinalRoots f k ↔ cofinalRoots g k := by
  have at_x {a b : ℤ[X]} (dv : a∣b) (x : ℤ) : a.eval x ∣ b.eval x := by
    obtain ⟨t,rfl⟩ := dv
    exact ⟨t.eval x,eval_mul⟩
  constructor
  · intro roots m mp B
    obtain ⟨j,e,ep,dv⟩ := h.clears
    obtain ⟨n,big,budget,hit⟩ := roots (m^(j*k+e)) (pow_pos mp _) B
    have raw := Int.natAbs_dvd_natAbs.mpr (hit.trans (at_x dv n))
    simp only [eval_mul,eval_pow,eval_X,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at raw
    exact ⟨n,big,budget,Int.ofNat_dvd_left.mpr (cancel_bounded_powers mp budget ep raw)⟩
  · intro roots m mp B
    obtain ⟨n,big,budget,hit⟩ := roots m mp B
    exact ⟨n,big,budget,hit.trans (at_x h.divides n)⟩

#print axioms cancel_bounded_powers
#print axioms cofinal_radical
end Arxiv.«2211.10788».FactorBudget
