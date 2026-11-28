import Erdos478RootValuationMatrix

/-! # Each distinct common residue root contributes a prime factor to the resultant -/
namespace Erdos478.RootValuation
open Finset Matrix Polynomial
open scoped Classical
noncomputable section

private theorem col_left {m n : ℕ} (f g : ℤ[X]) (hn : g.natDegree≤n)
    (i : Fin (m+n)) (j : Fin m) :
    sylvester f g m n i (Fin.castAdd n j)=(g*X^j.val).coeff i.val := by
  rw [coeff_mul_X_pow']
  simp only [sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc]
  split
  · rename_i h
    rw [if_pos h.1]
  · rename_i h
    by_cases le : j.val ≤ i.val
    · rw [if_pos le]
      exact (coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i.val-j.val)).symm
    · rw [if_neg le]

private theorem col_right {m n : ℕ} (f g : ℤ[X]) (hm : f.natDegree≤m)
    (i : Fin (m+n)) (j : Fin n) :
    sylvester f g m n i (Fin.natAdd m j)=(f*X^j.val).coeff i.val := by
  rw [coeff_mul_X_pow']
  simp only [sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc]
  split
  · rename_i h
    rw [if_pos h.1]
  · rename_i h
    by_cases le : j.val ≤ i.val
    · rw [if_pos le]
      exact (coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i.val-j.val)).symm
    · rw [if_neg le]

private theorem eval_sum {N : ℕ} (f : ℤ[X]) (h : f.natDegree<N) (x : ℤ) :
    (∑ i : Fin N, x^i.val*f.coeff i.val)=f.eval x := by
  rw [eval_eq_sum_range' h,Fin.sum_univ_eq_sum_range (fun i => x^i*f.coeff i) N]
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- For an integral polynomial pair of bounded degrees, distinct common roots
modulo p force the corresponding power of p into the Sylvester determinant. -/
theorem common_root_power {p m n r : ℕ} [Fact p.Prime] (f g : ℤ[X])
    (hm : f.natDegree≤m) (hn : g.natDegree≤n) (hr : r≤m+n) (a : Fin r → ℤ)
    (inj : Function.Injective fun i => (a i : ZMod p))
    (hf : ∀ i, (p:ℤ) ∣ f.eval (a i)) (hg : ∀ i, (p:ℤ) ∣ g.eval (a i)) :
    p^r ∣ (resultant f g m n).natAbs := by
  apply prime_power_det hr a inj (sylvester f g m n)
  intro i j
  induction j using Fin.addCases with
  | left j =>
    have hdeg : (g*X^j.val).natDegree<m+n := by
      have le := natDegree_mul_le (p:=g) (q:=X^j.val)
      rw [natDegree_X_pow] at le
      omega
    simp only [Matrix.mul_apply,eval_row,col_left f g hn]
    rw [eval_sum _ hdeg,eval_mul,eval_pow,eval_X]
    exact dvd_mul_of_dvd_left (hg i) _
  | right j =>
    have hdeg : (f*X^j.val).natDegree<m+n := by
      have le := natDegree_mul_le (p:=f) (q:=X^j.val)
      rw [natDegree_X_pow] at le
      omega
    simp only [Matrix.mul_apply,eval_row,col_right f g hm]
    rw [eval_sum _ hdeg,eval_mul,eval_pow,eval_X]
    exact dvd_mul_of_dvd_left (hf i) _

/-- A finite set of common roots, with the left input monic. The bound allows
arbitrary reduction behaviour of the right input and arbitrary small primes. -/
theorem common_root_finset {p : ℕ} [Fact p.Prime] (f g : ℤ[X]) (mon : f.Monic)
    (C : Finset (ZMod p)) (hf : ∀ x∈C, (f.map (Int.castRingHom (ZMod p))).IsRoot x)
    (hg : ∀ x∈C, (g.map (Int.castRingHom (ZMod p))).IsRoot x) :
    p^C.card ∣ (resultant f g f.natDegree g.natDegree).natAbs := by
  let φ := Int.castRingHom (ZMod p)
  let F := f.map φ
  have subset : C⊆F.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((mem_roots (mon.map φ).ne_zero).mpr (hf x hx))
  have bound : C.card≤f.natDegree :=
    (card_le_card subset).trans (F.roots.toFinset_card_le.trans (F.card_roots'.trans (mon.natDegree_map φ).le))
  let e : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let a (i : Fin C.card) : ℤ := (e i).val.val
  have cast (i : Fin C.card) : φ (a i)=(e i).val := by simp [φ,a]
  have inj : Function.Injective fun i => (a i : ZMod p) := by
    intro i j eq
    apply e.injective
    apply Subtype.ext
    change φ (a i)=φ (a j) at eq
    exact (cast i).symm.trans (eq.trans (cast j))
  have root (u : ℤ[X]) (hu : ∀ x∈C, (u.map φ).IsRoot x) (i : Fin C.card) :
      (p:ℤ) ∣ u.eval (a i) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    change φ (u.eval (a i))=0
    rw [←eval_map_apply,cast]
    exact hu _ (e i).prop
  exact common_root_power f g le_rfl le_rfl (by omega) a inj (root f hf) (root g hg)

#print axioms common_root_finset
#print axioms common_root_power
end
end Erdos478.RootValuation
