import Mathlib

/-! A translate of consecutive offsets in which each radicand has a distinct prime of valuation one. -/

set_option pp.fullNames true

namespace PolyTime.RadicalShift

theorem label_primes (n : ℕ) :
    ∃ p : Fin n → ℕ, Function.Injective p ∧
      ∀ i, (p i).Prime ∧ n < p i ∧ p i ≤ 2^(2*n) := by
  choose p hp using fun i : Fin n => Nat.exists_prime_lt_and_le_two_mul
    (2^(n+i.val)) (by positivity)
  have bound (i : Fin n) : p i ≤ 2^(n+i.val+1) := by
    simpa [pow_succ,Nat.mul_comm] using (hp i).2.2
  have inc : StrictMono p := by
    intro i j lt
    exact (bound i).trans_lt ((Nat.pow_le_pow_right (by decide : 0<2)
      (show n+i.val+1 ≤ n+j.val by have := (show i.val < j.val from lt); omega)).trans_lt (hp j).2.1)
  refine ⟨p,inc.injective,fun i => ⟨(hp i).1,?_,?_⟩⟩
  · exact (show n<2^n from Nat.lt_two_pow_self).trans ((Nat.pow_le_pow_right (by decide) (Nat.le_add_right n i.val)).trans_lt (hp i).2.1)
  · exact (bound i).trans (Nat.pow_le_pow_right (by decide) (by have := i.isLt; omega))

theorem labelled_translate (n K : ℕ) :
    ∃ (T : ℕ) (p : Fin n → ℕ), K≤T ∧ T < (K+2)*2^(4*n^2) ∧
      ∀ i, (p i).Prime ∧ p i ∣ T+i.val ∧ ¬(p i)^2 ∣ T+i.val ∧
        ∀ j : Fin n, p i ∣ T+j.val → j=i := by
  classical
  obtain ⟨p,inj,prop⟩ := label_primes n
  let q (i : Fin n) := p i ^ 2
  let Q := ∏ i, q i
  let a (i : Fin n) := p i - i.val
  have nonzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), q i ≠ 0 :=
    fun i _ => pow_ne_zero _ (prop i).1.ne_zero
  have pair : Set.Pairwise (↑(Finset.univ : Finset (Fin n))) (Function.onFun Nat.Coprime q) := by
    intro i _ j _ ne
    exact (((Nat.coprime_primes (prop i).1 (prop j).1).mpr (inj.ne ne)).pow_left _).pow_right _
  let c := Nat.chineseRemainderOfFinset a q Finset.univ nonzero pair
  have small : c.val < Q := Nat.chineseRemainderOfFinset_lt_prod a q nonzero pair
  have Qpos : 0<Q := Nat.zero_lt_of_lt small
  let T := K*Q+c.val
  have Qbound : Q ≤ 2^(4*n^2) := by
    calc
      _ ≤ ∏ _i : Fin n, (2^(2*n))^2 := Finset.prod_le_prod' (fun i _ => Nat.pow_le_pow_left (prop i).2.2 _)
      _ = _ := by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]; rw [←pow_mul,←pow_mul]; congr 1; ring
  refine ⟨T,p,?_,?_,?_⟩
  · exact (Nat.le_mul_of_pos_right _ Qpos).trans (Nat.le_add_right _ _)
  · calc
      T < (K+1)*Q := by dsimp [T]; rw [Nat.add_mul,one_mul]; omega
      _ ≤ (K+2)*2^(4*n^2) := Nat.mul_le_mul (by omega) Qbound
  · intro i
    have pi := (prop i).1
    have below := i.isLt.trans (prop i).2.1
    have multiple : q i ∣ K*Q := (Finset.dvd_prod_of_mem q (Finset.mem_univ i)).trans (dvd_mul_left _ _)
    have eqn : T+i.val ≡ p i [MOD q i] := by
      have z : K*Q ≡ 0 [MOD q i] := Nat.modEq_zero_iff_dvd.mpr multiple
      have h := (z.add (c.property i (Finset.mem_univ _))).add_right i.val
      simpa [T,a,Nat.sub_add_cancel below.le] using h
    have div := (eqn.dvd_iff (show p i ∣ q i by exact dvd_pow_self _ (by decide : 2 ≠ 0))).mpr (dvd_refl _)
    refine ⟨pi,div,fun h => ?_,fun j hj => ?_⟩
    · have bad := (eqn.dvd_iff (dvd_refl _)).mp h
      have le := Nat.le_of_dvd pi.pos bad
      change p i ^ 2 ≤ p i at le
      nlinarith [pi.two_le]
    · have eqmod := (Nat.modEq_zero_iff_dvd.mpr hj).trans (Nat.modEq_zero_iff_dvd.mpr div).symm
      have back := Nat.ModEq.add_left_cancel' T eqmod
      apply Fin.ext
      change j.val % p i = i.val % p i at back
      rwa [Nat.mod_eq_of_lt (j.isLt.trans (prop i).2.1), Nat.mod_eq_of_lt below] at back

#print axioms PolyTime.RadicalShift.label_primes
#print axioms PolyTime.RadicalShift.labelled_translate

end PolyTime.RadicalShift
