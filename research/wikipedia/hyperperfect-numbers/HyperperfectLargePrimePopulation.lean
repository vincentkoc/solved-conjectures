import HyperperfectCofactorDivisors

/-! # Counting hyperperfect numbers with a large simple prime factor -/

open Finset Nat
open scoped ArithmeticFunction.sigma

namespace HyperperfectNumber.Population

theorem cofactor_size {m : ℕ} (hm : 1 < m) :
    0 < cofactorBound m ∧ cofactorBound m ≤ m^4 := by
  have proper : 1 ≤ properSum m := single_le_sum (f:=fun d : ℕ ↦ d) (fun _ _ ↦ Nat.zero_le _)
    (one_mem_properDivisors_iff_one_lt.mpr hm)
  have sig : σ 1 m = properSum m + m := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; rfl
  have s : σ 1 m ≤ m*m := by
    rw [ArithmeticFunction.sigma_one_apply]
    calc
      _ ≤ ∑ _d ∈ m.divisors,m := sum_le_sum (fun d hd ↦ Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
      _ = m.divisors.card*m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (card_divisors_le_self _)
  have bound : cofactorBound m ≤ (m+1)*(m*m) := by
    unfold cofactorBound
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans s)) (by omega)
  refine ⟨by unfold cofactorBound; omega, bound.trans ?_⟩
  have sq : m+1 ≤ m*m := by nlinarith [Nat.mul_le_mul hm hm]
  calc
    _ ≤ (m*m)*(m*m) := Nat.mul_le_mul_right _ sq
    _ = _ := by ring

theorem composite {n k : ℕ} (h : IsHyperperfect k n) : ¬ n.Prime := by
  intro hp
  have e := h.2.2
  rw [hp.properDivisors] at e
  simp at e
  exact hp.ne_one e

noncomputable def simpleProducts (X Y : ℕ) : Finset ℕ :=
  (Ioc 1 (X/Y)).biUnion fun m ↦ (candidatePrimes m (X+1)).image (m*·)

theorem mem_simpleProducts {n p k X Y : ℕ} (h : IsHyperperfect k n)
    (size : n ≤ X) (hp : p.Prime) (large : Y < p) (hy : 0 < Y)
    (dvd : p ∣ n) (simple : ¬ p^2 ∣ n) : n ∈ simpleProducts X Y := by
  classical
  let m := n/p
  have product : m*p=n := Nat.div_mul_cancel dvd
  have np : 0 < n := (by decide : 0 < 1).trans h.2.1
  have mp : 0 < m := Nat.div_pos (Nat.le_of_dvd np dvd) hp.pos
  have many : 1 < m := by
    by_contra! le
    have : m=1 := by omega
    rw [this,one_mul] at product
    exact composite h (product ▸ hp)
  have small : m ≤ X/Y := (Nat.le_div_iff_mul_le hy).mpr
    ((Nat.mul_le_mul_left m large.le).trans (product ▸ size))
  have cop : m.Coprime p := hp.coprime_iff_not_dvd.mpr (by
    intro hd; apply simple
    rw [←product,pow_two]
    exact Nat.mul_dvd_mul_right hd p) |>.symm
  have ps : p ≤ X := (Nat.le_of_dvd (by have := h.2.1; omega) dvd).trans size
  apply mem_biUnion.mpr
  refine ⟨m,mem_Ioc.mpr ⟨many,small⟩,mem_image.mpr ⟨p,?_,product⟩⟩
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,cop,k,product ▸ h⟩

theorem simple_count {X Y D : ℕ}
    (bound : ∀ m ∈ Ioc 1 (X/Y), (cofactorBound m).divisors.card ≤ D) :
    (simpleProducts X Y).card ≤ (X/Y)*D := by
  classical
  calc
    _ ≤ ∑ m ∈ Ioc 1 (X/Y), ((candidatePrimes m (X+1)).image (m*·)).card := card_biUnion_le
    _ ≤ ∑ _m ∈ Ioc 1 (X/Y),D := sum_le_sum (fun m hm ↦
      card_image_le.trans ((cofactor_count m _ (mem_Ioc.mp hm).1).trans (bound m hm)))
    _ = (X/Y-1)*D := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.sub_le ..)

end HyperperfectNumber.Population

#print axioms HyperperfectNumber.Population.cofactor_size
#print axioms HyperperfectNumber.Population.composite
#print axioms HyperperfectNumber.Population.mem_simpleProducts
#print axioms HyperperfectNumber.Population.simple_count
