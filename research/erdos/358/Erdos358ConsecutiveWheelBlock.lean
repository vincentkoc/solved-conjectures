import Erdos358WheelOffsets

/-! Count and sum every prime in a wheel interval whose surviving offsets are prime. -/

open Finset

namespace Erdos358Wheel

def primeInterval (l u : ℕ) := (Icc l u).filter Nat.Prime

noncomputable def point (W C : ℕ) {s : ℕ} (u : Fin s × Bool) : ℕ :=
  if u.2 then C + offset W u.1 else C - offset W u.1

theorem offset_coprime_sub {W C y : ℕ} (h : W ∣ C) (hy : y ≤ C) (hc : W.Coprime y) :
    W.Coprime (C-y) := by
  refine Nat.coprime_of_dvd fun p hp hw hd => hp.ne_one ?_
  exact Nat.eq_one_of_dvd_coprimes hc hw ((Nat.dvd_sub_iff_right hy (hw.trans h)).mp hd)

theorem point_injective {W C i : ℕ} (hW : 0 < W) (hC : offset W i ≤ C) :
    Function.Injective (point W C (s := i+1)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ he
  have ma := offset_strictMono hW
  have ha := (ma.monotone (Nat.le_of_lt_succ a.isLt)).trans hC
  have hc := (ma.monotone (Nat.le_of_lt_succ c.isLt)).trans hC
  have pa := (offset_spec hW a).1
  have pc := (offset_spec hW c).1
  cases b <;> cases d <;> simp only [point, Bool.false_eq_true, if_false, if_true] at he
  all_goals first | omega | congr 2; apply Fin.ext; apply ma.injective; omega

theorem primeInterval_eq {W C i : ℕ} (hW : 1 < W) (hc : W ∣ C) (hl : W+offset W i < C)
    (hp : ∀ u : Fin (i+1) × Bool, (point W C u).Prime) :
    primeInterval (C-offset W i) (C+offset W i) = univ.image (point W C (s := i+1)) := by
  ext y
  simp only [primeInterval, mem_filter, mem_Icc, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hprime⟩
    have cop : W.Coprime y := (hprime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    have hne : C ≠ y := fun he => by
      subst y
      have := Nat.eq_one_of_dvd_coprimes cop (dvd_refl W) hc
      omega
    rcases lt_or_gt_of_ne hne with hy|hy
    · have hv : W.Coprime (y-C) := by
        apply (Nat.coprime_add_iff_left hc).mp
        rwa [Nat.sub_add_cancel hy.le]
      obtain ⟨j, hj, he⟩ := (offset_prefix (by omega : 0 < W) (show y-C ≤ offset W i by omega)).mp
        ⟨by omega, hv⟩
      exact ⟨(⟨j, by omega⟩,true), by simp [point, he]; omega⟩
    · obtain ⟨j, hj, he⟩ := (offset_prefix (by omega : 0 < W) (show C-y ≤ offset W i by omega)).mp
        ⟨by omega, offset_coprime_sub hc hy.le cop⟩
      exact ⟨(⟨j, by omega⟩,false), by simp [point, he]; omega⟩
  · rintro ⟨⟨j,b⟩,rfl⟩
    have hv := (offset_strictMono (by omega : 0 < W)).monotone (Nat.le_of_lt_succ j.isLt)
    refine ⟨?_,hp (j,b)⟩
    cases b <;> simp [point] <;> omega

/-- Exactly 2(i+1) consecutive primes have common average C. -/
theorem primeInterval_profile {W C i : ℕ} (hW : 1 < W) (hc : W ∣ C) (hl : W+offset W i < C)
    (hp : ∀ u : Fin (i+1) × Bool, (point W C u).Prime) :
    let S := primeInterval (C-offset W i) (C+offset W i)
    S.card = 2*(i+1) ∧ ∑ p ∈ S, p = 2*(i+1)*C := by
  dsimp only
  rw [primeInterval_eq hW hc hl hp]
  have hi := point_injective (i := i) (by omega : 0 < W) (show offset W i ≤ C by omega)
  constructor
  · rw [card_image_of_injective _ hi]
    simp [Nat.mul_comm]
  · rw [sum_image (fun a _ b _ hab => hi hab)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, point, if_true, Bool.false_eq_true, if_false]
    have ht (j : Fin (i+1)) : C+offset W j+(C-offset W j) = 2*C := by
      have := (offset_strictMono (by omega : 0 < W)).monotone (Nat.le_of_lt_succ j.isLt)
      omega
    simp [ht, mul_comm, mul_left_comm]

end Erdos358Wheel

#print axioms Erdos358Wheel.primeInterval_profile
