import Erdos358WheelAdmissibility
import Erdos358WheelOffsets
import FormalConjectures.Paper.PrimeTuples

/-! Apply the pinned qualitative prime-tuples hypothesis to all rows at once. -/

namespace Erdos358Wheel

abbrev PrimeTuples := type_of% @PrimeTuplesConjecture.prime_tuples_conjecture

theorem simultaneous {ι : Type*} [Fintype ι] (hD : PrimeTuples) (a b : ι → ℕ) {K : ℕ}
    (hk : 2 ≤ Fintype.card ι) (hsize : Fintype.card ι ≤ K) (ha : ∀ i, 0 < a i)
    (hsmall : ∀ p, p.Prime → p ≤ K → ∀ i, ¬ p ∣ b i)
    (hlarge : ∀ p, p.Prime → K < p → ∀ i, ¬ p ∣ a i) :
    Set.Infinite {n : ℕ | ∀ i, (a i*n+b i).Prime} := by
  classical
  let e := Fintype.equivFin ι
  have adm := admissible (fun j => a (e.symm j)) (fun j => b (e.symm j))
    (K := K) (by simpa using hsize) (fun p hp hh i => hsmall p hp hh _)
    (fun p hp hh i => hlarge p hp hh _)
  have hh := hD hk (fun j => ⟨a (e.symm j),ha _⟩) (fun j => b (e.symm j)) adm
  refine hh.mono fun n hn i => ?_
  simpa using hn (e i)

def wheel (k : ℕ) := (2*k*k).factorial
def slope (W i : ℕ) := W*(W/(2*(i+1)))
noncomputable def base (W k : ℕ) := W + offset W k + 1
noncomputable def constant (W k i j : ℕ) (b : Bool) :=
  if b then slope W i*base W k+offset W j else slope W i*base W k-offset W j

theorem wheel_gt_one {k : ℕ} (hk : 0 < k) : 1 < wheel k := by
  have h : 2 ≤ 2*k*k := by nlinarith [Nat.mul_self_le_mul_self (show 1 ≤ k by omega)]
  exact (show 1 < Nat.factorial 2 by decide).trans_le (Nat.factorial_le h)

theorem length_dvd {i k : ℕ} (hi : i < k) : 2*(i+1) ∣ wheel k := by
  apply Nat.dvd_factorial (by positivity)
  have := Nat.le_mul_of_pos_right (2*k) (show 0 < k by omega)
  omega

theorem slope_identity {k i : ℕ} (hi : i < k) : 2*(i+1)*slope (wheel k) i = wheel k*wheel k := by
  rw [slope, mul_left_comm, Nat.mul_div_cancel' (length_dvd hi)]

theorem slope_pos {k i : ℕ} (hi : i < k) : 0 < slope (wheel k) i := by
  have h := slope_identity hi
  have hw := wheel_gt_one (show 0 < k by omega)
  by_contra! hz
  rw [Nat.le_zero.mp hz, mul_zero] at h
  exact (Nat.mul_ne_zero (by omega) (by omega)) h.symm

theorem offset_le_base {k j i : ℕ} (hi : i < k) (hj : j ≤ k) :
    offset (wheel k) j ≤ slope (wheel k) i * base (wheel k) k := by
  have hw := wheel_gt_one (show 0 < k by omega)
  have hh := (offset_strictMono (by omega : 0 < wheel k)).monotone hj
  have hB := Nat.le_mul_of_pos_left (base (wheel k) k) (slope_pos hi)
  exact (show offset (wheel k) j ≤ base (wheel k) k by unfold base; omega).trans hB

/-- For arbitrarily large parameters all signed offsets in all rows are prime. -/
theorem prime_rows (hD : PrimeTuples) {k : ℕ} (hk : 0 < k) :
    Set.Infinite {n : ℕ | ∀ (i j : Fin k) (b : Bool),
      (slope (wheel k) i * n + constant (wheel k) k i j b).Prime} := by
  classical
  let W := wheel k
  let a (z : Fin k × Fin k × Bool) := slope W z.1
  let b (z : Fin k × Fin k × Bool) := constant W k z.1 z.2.1 z.2.2
  have hcard : Fintype.card (Fin k × Fin k × Bool) = 2*k*k := by simp; ring
  have hw : 1 < W := wheel_gt_one hk
  have hh := simultaneous hD a b (K := 2*k*k) (by rw [hcard]; nlinarith [Nat.mul_self_le_mul_self hk])
    hcard.le (fun i => slope_pos i.1.isLt) (by
      intro p hp h z
      obtain ⟨i,j,c⟩ := z
      have hpW : p ∣ W := hp.dvd_factorial.mpr h
      have hd : p ∣ slope W i*base W k := (hpW.trans (dvd_mul_right W _)).trans (dvd_mul_right _ _)
      have hcop := (offset_spec (by omega : 0 < W) j).2
      have hno : ¬ p ∣ offset W j := fun t => hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop hpW t)
      have hle := offset_le_base i.isLt j.isLt.le
      change ¬ p ∣ (if c then slope W i*base W k+offset W j else slope W i*base W k-offset W j)
      cases c
      · exact fun h => hno ((Nat.dvd_sub_iff_right hle hd).mp h)
      · exact fun h => hno ((Nat.dvd_add_right hd).mp h)) (by
      intro p hp h z hd
      have de : slope W z.1 ∣ W*W := ⟨2*((z.1 : ℕ)+1), by
        rw [mul_comm (slope W _)]
        exact (slope_identity z.1.isLt).symm⟩
      have hpW := (hp.dvd_mul.mp (hd.trans de)).elim id id
      exact (not_le_of_gt h) (hp.dvd_factorial.mp hpW))
  apply hh.mono
  intro n hn i j c
  change ∀ z, (a z * n + b z).Prime at hn
  exact hn (i,j,c)

end Erdos358Wheel

#print axioms Erdos358Wheel.prime_rows
