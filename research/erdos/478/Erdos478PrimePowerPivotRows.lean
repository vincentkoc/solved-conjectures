import Mathlib

/-! Among integer values at finitely many nodes, choose one whose prime
power divisibility is maximal. The divided difference at this node bounds
the prime mass at each remaining node. Zeros are eligible as pivots. -/
namespace Erdos478.TrimmedSchur
open Finset Polynomial
open scoped Polynomial

def ord (q : ℕ) (z : ℤ) : ℕ := z.natAbs.factorization q

theorem own_power (q : ℕ) (z : ℤ) : (q:ℤ)^ord q z ∣ z := by
  rw [←Nat.cast_pow,Int.natCast_dvd]
  exact Nat.ordProj_dvd ..

theorem power_le {q : ℕ} (prime : q.Prime) {z : ℤ} (nz : z≠0) {k : ℕ} (h : (q:ℤ)^k∣z) :
    k≤ord q z := by
  rw [←Nat.cast_pow,Int.natCast_dvd] at h
  exact (prime.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr nz)).mp h

theorem pick_pivot {q : ℕ} (prime : q.Prime) (S : Finset ℕ) (nonempty : S.Nonempty) (v : ℕ → ℤ) :
    ∃ a∈S,∀ i∈S,((q:ℤ)^ord q (v i)∣v a) ∧ (v i=0 → v a=0) := by
  classical
  by_cases zero : ∃ a∈S,v a=0
  · obtain ⟨a,ha,e⟩ := zero
    exact ⟨a,ha,fun _ _ ↦ ⟨e ▸ dvd_zero _,fun _ ↦ e⟩⟩
  obtain ⟨a,ha,top⟩ := S.exists_max_image (fun i ↦ ord q (v i)) nonempty
  have nz {i : ℕ} (hi : i∈S) : v i≠0 := fun e ↦ zero ⟨i,hi,e⟩
  refine ⟨a,ha,fun i hi ↦ ⟨?_,fun e ↦ (nz hi e).elim⟩⟩
  rw [←Nat.cast_pow,Int.natCast_dvd]
  exact (prime.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr (nz ha))).mpr (top i hi)

noncomputable def difference (g : ℤ[X]) (c : ℤ) := g /ₘ (X-C c)

theorem difference_eval (g : ℤ[X]) (c x : ℤ) : g.eval x-g.eval c=(x-c)*(difference g c).eval x := by
  have eq := congrArg (Polynomial.eval x) (modByMonic_add_div g (X-C c))
  rw [modByMonic_X_sub_C_eq_C_eval] at eq
  simp only [eval_add,eval_C,eval_mul,eval_sub,eval_X] at eq
  change _=(x-c)*(g /ₘ (X-C c)).eval x
  linarith

theorem difference_monic {g : ℤ[X]} (mon : g.Monic) {n : ℕ} (deg : g.natDegree=n+1) (c : ℤ) :
    (difference g c).Monic ∧ (difference g c).natDegree=n := by
  have nd : g.degree≠0 := by
    rw [degree_eq_natDegree mon.ne_zero,deg]
    exact_mod_cast Nat.succ_ne_zero n
  refine ⟨?_,?_⟩
  · change (g /ₘ (X-C c)).leadingCoeff=1
    rw [leadingCoeff_divByMonic_X_sub_C g nd,mon.leadingCoeff]
  · rw [difference,natDegree_divByMonic g (monic_X_sub_C c),natDegree_X_sub_C,deg]
    omega

theorem pivot_step {q : ℕ} (prime : q.Prime) {v w d h : ℤ}
    (factor : v-w=d*h) (pivot : (q:ℤ)^ord q v ∣ w) (zero : v=0 → w=0) (ne : d*h≠0) :
    v≠0 ∧ ord q v≤ord q d+ord q h := by
  have nz : v≠0 := fun e ↦ ne (by rw [←factor,e,zero e,sub_self])
  have dv := dvd_sub (own_power q v) pivot
  rw [factor] at dv
  have le := power_le prime ne dv
  simpa only [ord,Int.natAbs_mul,Nat.factorization_mul
    (Int.natAbs_ne_zero.mpr (left_ne_zero_of_mul ne)) (Int.natAbs_ne_zero.mpr (right_ne_zero_of_mul ne)),Finsupp.add_apply] using And.intro nz le

end Erdos478.TrimmedSchur

#print axioms Erdos478.TrimmedSchur.ord
#print axioms Erdos478.TrimmedSchur.own_power
#print axioms Erdos478.TrimmedSchur.power_le
#print axioms Erdos478.TrimmedSchur.pick_pivot
#print axioms Erdos478.TrimmedSchur.difference
#print axioms Erdos478.TrimmedSchur.difference_eval
#print axioms Erdos478.TrimmedSchur.difference_monic
#print axioms Erdos478.TrimmedSchur.pivot_step
