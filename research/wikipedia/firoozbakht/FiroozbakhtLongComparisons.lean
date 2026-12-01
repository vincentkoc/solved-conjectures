import Mathlib

/-! Coarse secant bounds obtained from a bounded increase on every doubling interval. -/

open Filter
open scoped Topology
namespace Firoozbakht.GlobalInversions

theorem long_chord {f : ℕ → ℝ} (mono : Monotone f) {B : ℝ} (bpos : 0 ≤ B)
    {i j : ℕ} (ip : 0 < i) (rise : ∀ a ≥ i, f (2*a)-f a ≤ B) :
    (i:ℝ)*(f j-f i) ≤ B*j := by
  have iterate (k : ℕ) : f ((k+1)*i) ≤ f i+k*B := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ge : i ≤ (k+1)*i := by nlinarith
      have le : (k+1+1)*i ≤ 2*((k+1)*i) := by nlinarith
      have inc := rise _ ge
      have sm := mono le
      push_cast
      linarith
  let k := j/i
  have up : j ≤ (k+1)*i := by
    have eq := Nat.mod_add_div j i
    have rem := Nat.mod_lt j ip
    dsimp [k]; rw [Nat.add_mul,one_mul,Nat.mul_comm (j/i) i]; omega
  have bound : f j-f i ≤ (k:ℝ)*B := by linarith only [mono up,iterate k]
  have floor : k*i≤j := Nat.div_mul_le_self j i
  calc (i:ℝ)*(f j-f i) ≤ i*(k*B) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = B*(k*i) := by ring
    _ ≤ B*j := mul_le_mul_of_nonneg_left (by exact_mod_cast floor) bpos

/-- Bounded dyadic increments force sublinear growth. -/
theorem sublinear_of_doubling {f : ℕ → ℝ} (mono : Monotone f) (pos : ∀ i, 0 ≤ f i)
    {B : ℝ} (bp : 0 ≤ B) (rise : ∀ᶠ i in atTop, f (2*i)-f i ≤ B) :
    Tendsto (fun n : ℕ => f n/(n+1)) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp rise
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨i,hi⟩ := exists_nat_gt (max (max (A:ℝ) 1) (2*B/ε))
  have al : (A:ℝ) ≤ i := (le_max_left (A:ℝ) 1).trans ((le_max_left _ _).trans hi.le)
  have ia : A ≤ i := by exact_mod_cast al
  have ipos : 0 < (i:ℝ) := by linarith only [(le_max_right (A:ℝ) 1).trans ((le_max_left _ _).trans hi.le)]
  have ie : 2*B < (i:ℝ)*ε := (div_lt_iff₀ ep).mp ((le_max_right _ _).trans_lt hi)
  have big := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (2*f i/ε)
  filter_upwards [big] with n hn
  have ne := (div_lt_iff₀ ep).mp hn
  have sub := long_chord (j:=n) mono bp (show 0 < i by exact_mod_cast ipos)
    (fun a ha => hA a (ia.trans ha))
  have chord : f n-f i ≤ B*n/i := (le_div_iff₀ ipos).mpr (by linarith only [sub])
  have bd : B*n/i ≤ ε*n/2 := by
    rw [div_le_iff₀ ipos]
    nlinarith only [mul_le_mul_of_nonneg_right ie.le (Nat.cast_nonneg (α:=ℝ) n)]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (pos n) (by positivity)),
    div_lt_iff₀ (by positivity : (0:ℝ)<n+1)]
  linarith

/-- Secants spanning at least a doubling eventually obey any fixed positive relative slope. -/
theorem long_comparisons {f : ℕ → ℝ} (mono : Monotone f) (growth : Tendsto f atTop atTop)
    {B : ℝ} (bp : 0 ≤ B) (rise : ∀ᶠ i in atTop, f (2*i)-f i ≤ B)
    {ε : ℝ} (ep : 0<ε) : ∀ᶠ i in atTop, ∀ j : ℕ, 2*i ≤ j →
      f j-f i < ε*(f i/(i+1))*((j:ℝ)-i) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp rise
  filter_upwards [eventually_ge_atTop (max A 1),growth.eventually_gt_atTop (4*B/ε)]
    with i hi large j span
  have ip : 0 < i := by omega
  have ir : (1:ℝ) ≤ i := by exact_mod_cast ip
  have ij : (2:ℝ)*i ≤ j := by exact_mod_cast span
  have chord := long_chord (j:=j) mono bp ip
    (fun a ha => hA a (by omega))
  have slope : 4*B < f i*ε := (div_lt_iff₀ ep).mp large
  have gain : 2*B*(i+1) < ε*f i*i := by
    nlinarith only [mul_lt_mul_of_pos_right slope (by positivity : (0:ℝ) < i),
      mul_le_mul_of_nonneg_left ir bp]
  have delta : 0<(j:ℝ)-i := by linarith
  have zl : (0:ℝ)≤B*(i+1) := by positivity
  have endpt := mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ 2*((j:ℝ)-i) by linarith) zl
  have cross := mul_lt_mul_of_pos_right gain delta
  have c := mul_le_mul_of_nonneg_right chord (show (0:ℝ) ≤ i+1 by positivity)
  apply (mul_lt_mul_iff_of_pos_left (by positivity : (0:ℝ) < i)).mp
  apply (mul_lt_mul_iff_of_pos_right (by positivity : (0:ℝ) < i+1)).mp
  field_simp
  by_contra! neg
  linarith only [c,endpt,cross,mul_le_mul_of_nonneg_right neg (Nat.cast_nonneg (α:=ℝ) i)]

#print axioms Firoozbakht.GlobalInversions.long_chord
#print axioms Firoozbakht.GlobalInversions.sublinear_of_doubling
#print axioms Firoozbakht.GlobalInversions.long_comparisons
end Firoozbakht.GlobalInversions
