import CunninghamPrimeSeedVariance
import CunninghamSemiprimeBudget
import CunninghamPrimeSieveDistribution

/-! Bombieri–Vinogradov's discrepancy controls the mean square of the
number of selected prime moduli at which a prime seed hits a unit class. -/
namespace CunninghamChain.PrivateFactors
open Finset ElliottHalberstamConjecture PrimeSeedSieve

private theorem count_one (x : ℕ) {q : ℕ} (hq : q.Prime) (a : (q : ℕ)→ZMod q)
    (unit : IsUnit (a q)) :
    |(∑ n∈x.primesLE,indicator (fun (n k : ℕ) => (n:ZMod k)=a k) n q) -
      x.primeCounting*(1/(q.totient:ℝ))| ≤ E x q := by
  classical
  have h := prime_residue_intersection x {q} (by simpa using hq) (fun k => {a k})
    (by simpa using unit)
  simpa [indicator,sum_boole] using h

private theorem count_two (x : ℕ) {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (ne : q≠r)
    (a : (q : ℕ)→ZMod q) (uq : IsUnit (a q)) (ur : IsUnit (a r)) :
    |(∑ n∈x.primesLE,indicator (fun (n k : ℕ) => (n:ZMod k)=a k) n q *
        indicator (fun (n k : ℕ) => (n:ZMod k)=a k) n r) -
      x.primeCounting*((1/(q.totient:ℝ))*(1/(r.totient:ℝ)))| ≤ E x (q*r) := by
  classical
  have h := prime_residue_intersection x {q,r} (by simpa using And.intro hq hr) (fun k => {a k})
    (by simpa using And.intro uq ur)
  have eq (n : ℕ) : indicator (fun (n k : ℕ) => (n:ZMod k)=a k) n q *
      indicator (fun (n k : ℕ) => (n:ZMod k)=a k) n r =
      (if (n:ZMod q)=a q ∧ (n:ZMod r)=a r then (1:ℝ) else 0) := by
    by_cases hq : (n:ZMod q)=a q <;> by_cases hr : (n:ZMod r)=a r <;> simp [indicator,hq,hr]
  simp_rw [eq]
  simpa [sum_boole,ne,mul_comm] using h

theorem residue_variance (x y : ℕ) (S : Finset ℕ) (pr : ∀ q∈S, Nat.Prime q)
    (small : ∀ q∈S,q≤y) (a : (q : ℕ)→ZMod q) (unit : ∀ q∈S, IsUnit (a q)) :
    let μ := ∑ q∈S,1/(q.totient:ℝ)
    let B := ∑ k∈Icc 1 (y*y), E x k
    ∑ p∈x.primesLE, ((∑ q∈S,indicator (fun (p k : ℕ) => (p:ZMod k)=a k) p q) - μ)^2 ≤
      x.primeCounting*μ+(3+2*μ)*B := by
  classical
  let μ := ∑ q∈S,1/(q.totient:ℝ)
  let B := ∑ k∈Icc 1 (y*y), E x k
  have card : x.primesLE.card=x.primeCounting := Nat.primesLE_card_eq_primeCounting x
  dsimp only
  rw [←card]
  apply variance_bound x.primesLE S _ (fun q => 1/(q.totient:ℝ)) B (fun _ _ => by positivity)
  · rw [sum_comm,mul_sum,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    refine le_trans (b := ∑ q∈S,E x q) (sum_le_sum fun q hq => ?_) ?_
    · simpa [card] using count_one x (pr q hq) a (unit q hq)
    · apply sum_le_sum_of_subset_of_nonneg _ (fun k hk _ => E_nonneg x k (mem_Icc.mp hk).1)
      intro q hq
      have h := small q hq
      exact mem_Icc.mpr ⟨(pr q hq).pos, h.trans (Nat.le_mul_self y)⟩
  · rw [sum_comm,mul_sum,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    refine le_trans (b := ∑ q∈S,∑ r∈S.erase q,E x (q*r)) (sum_le_sum fun q hq => ?_) ?_
    · rw [sum_comm,mul_sum,←sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro r hr
      obtain ⟨ne,mem⟩ := mem_erase.mp hr
      simpa [card] using count_two x (pr q hq) (pr r mem) ne.symm a (unit q hq) (unit r mem)
    · exact prime_pair_budget S pr small (E x) (fun k hk => E_nonneg x k hk)

#print axioms residue_variance
end CunninghamChain.PrivateFactors
