import LittlewoodPellArchimedean
import LittlewoodPellCoordinateLifting

/-! Simultaneous real and p-adic estimates along the same Pell orbit. -/
noncomputable section
open Pell Real Filter
namespace LittlewoodConjecture.QuadraticPell

def denominator {d : ℤ} (c p : ℕ) (a : Solution₁ d) (k : ℕ) : ℕ :=
  c * (a ^ (p ^ k)).y.natAbs

def mixed (p : ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  n * padicNorm p n * distToNearestInt (n * α)

theorem mixed_nonneg (p : ℕ) (α : ℝ) (n : ℕ) : 0 ≤ mixed p α n := by
  unfold mixed distToNearestInt
  have h : (0:ℝ) ≤ (padicNorm p n:ℝ) := Rat.cast_nonneg.mpr (padicNorm.nonneg _)
  positivity

theorem denom_bounds {p c : ℕ} (hp : p.Prime) (hc : 0 < c) {d : ℤ} (hd : 0 < d)
    (a : Solution₁ d) (hx : 0 < a.x) (hy : 0 < a.y) (div : (p:ℤ) ∣ a.y) (k : ℕ) :
    let n := denominator c p a k
    k < n ∧ p^k ∣ n ∧
      Real.log n ≤ Real.log c + (p:ℝ)^k * Real.log (eigenvalue a) := by
  let b := a^(p^k)
  have bx : 0 < b.x := Solution₁.x_pow_pos hx _
  have bypos : 0 < b.y := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero k hp.ne_zero)
    simpa only [b,hj] using Solution₁.y_pow_succ_pos hx hy j
  have ycast : (b.y.natAbs:ℤ) = b.y := Int.natAbs_of_nonneg bypos.le
  have ypos : 0 < b.y.natAbs := Int.natAbs_pos.mpr bypos.ne'
  have castR : (b.y.natAbs:ℝ) = b.y := by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) ycast
  have dv : p^k ∣ b.y.natAbs := by
    apply Int.natCast_dvd_natCast.mp
    rw [ycast,Nat.cast_pow]
    exact (pow_dvd_pow (p:ℤ) (Nat.le_succ k)).trans (prime_tower a hp.pos div k)
  have dvdn : p^k ∣ c*b.y.natAbs := dvd_mul_of_dvd_right dv c
  have rt : 1 ≤ Real.sqrt (d:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1≤d))
  have ey : (b.y:ℝ) ≤ eigenvalue b := by
    unfold eigenvalue
    nlinarith only [mul_le_mul_of_nonneg_left rt (by exact_mod_cast bypos.le : 0≤(b.y:ℝ)),
      (by exact_mod_cast bx : 0<(b.x:ℝ))]
  have ep : 0 < eigenvalue a := by unfold eigenvalue; positivity
  change k < c*b.y.natAbs ∧ _ ∧ _
  refine ⟨(Nat.lt_pow_self hp.one_lt).trans_le (Nat.le_of_dvd (Nat.mul_pos hc ypos) dvdn),dvdn,?_⟩
  have nbound := mul_le_mul_of_nonneg_left (castR.trans_le ey) (Nat.cast_nonneg (α:=ℝ) c)
  change Real.log ((c*b.y.natAbs:ℕ):ℝ) ≤ _
  rw [Nat.cast_mul]
  apply (Real.log_le_log (by positivity) nbound).trans
  have eb : 0 < eigenvalue b := lt_of_lt_of_le (by exact_mod_cast bypos) ey
  rw [Real.log_mul (by exact_mod_cast hc.ne') eb.ne']
  change Real.log c + Real.log (eigenvalue (a^(p^k))) ≤ _
  rw [eigenvalue_pow hd.le,Real.log_pow,Nat.cast_pow]

theorem norm_bound {p n k : ℕ} (hp : p.Prime) (h : p^k ∣ n) :
    (padicNorm p n : ℝ) ≤ ((p:ℝ)^k)⁻¹ := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := (padicNorm.dvd_iff_norm_le (p:=p) (n:=k) (z:=(n:ℤ))).mp (Int.natCast_dvd_natCast.mpr h)
  simp only [Int.cast_natCast,zpow_neg,zpow_natCast] at hz
  simpa only [Rat.cast_inv,Rat.cast_pow,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr hz

theorem mixed_bound {p c : ℕ} (hp : p.Prime) (hc : 0 < c) {d : ℤ} (hd : 0 < d)
    (a : Solution₁ d) (hx : 0 < a.x) (hy : 0 < a.y) (div : (p:ℤ) ∣ a.y) (A B : ℤ) (k : ℕ) :
    mixed p (surd A B c d) (denominator c p a k) ≤ (c:ℝ)*|(B:ℝ)| / (p:ℝ)^k := by
  let n := denominator c p a k
  let b := a^(p^k)
  have bx : 0 < b.x := Solution₁.x_pow_pos hx _
  have bypos : 0 < b.y := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero k hp.ne_zero)
    simpa only [b,hj] using Solution₁.y_pow_succ_pos hx hy j
  have ev := archimedean_bound hd b bx bypos A B hc
  have pn := norm_bound hp (denom_bounds hp hc hd a hx hy div k).2.1
  have h := mul_le_mul (show (n:ℝ)*distToNearestInt ((n:ℝ)*surd A B c d)≤_ from ev) pn
    (Rat.cast_nonneg.mpr (padicNorm.nonneg (p:=p) (n:ℚ))) (by positivity)
  change (n:ℝ)*(padicNorm p n:ℝ)*distToNearestInt ((n:ℝ)*surd A B c d) ≤ _
  rw [mul_right_comm,div_eq_mul_inv]
  exact h

#print axioms LittlewoodConjecture.QuadraticPell.denom_bounds
#print axioms LittlewoodConjecture.QuadraticPell.norm_bound
#print axioms LittlewoodConjecture.QuadraticPell.mixed_bound
end LittlewoodConjecture.QuadraticPell
