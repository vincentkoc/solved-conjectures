import MoserWormGridCode

/-! Equal-time polygonal interpolation of finitely many short planar increments. -/

set_option pp.fullNames true

namespace MoserWorm.RationalTests

open MoserWorm.FiniteTests

def ramp (t : ℝ) (k : ℕ) := max (t-k) 0 - max (t-(k+1:ℕ)) 0

theorem ramp_eq (t : ℝ) (k : ℕ) : ramp t k = min 1 (max 0 (t-k)) := by
  unfold ramp
  push_cast
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem ramp_mono {t u : ℝ} (h : t ≤ u) (k : ℕ) : ramp t k ≤ ramp u k := by
  rw [ramp_eq,ramp_eq]
  exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right h _))

theorem ramp_sum (m : ℕ) (t : ℝ) :
    ∑ k : Fin m, ramp t k.val = max t 0 - max (t-m) 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ k : Fin m, ramp t k.val) + ramp t m = _
    rw [ih]
    unfold ramp
    ring

theorem ramp_sum_in_time (m : ℕ) (t : Time) :
    ∑ k : Fin m, ramp ((m:ℝ)*t.val) k.val = (m:ℝ)*t.val := by
  rw [ramp_sum,max_eq_left (mul_nonneg (Nat.cast_nonneg m) t.2.1)]
  have hu : (m:ℝ)*t.val ≤ m := by simpa using mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg m : 0 ≤ (m:ℝ))
  rw [max_eq_right (sub_nonpos.mpr hu),sub_zero]

noncomputable def polygonPath {m : ℕ} (v : Fin m → Plane) (t : Time) : Plane :=
  ∑ k, ramp ((m:ℝ)*t.val) k.val • v k

theorem polygon_lipschitz {m : ℕ} (hm : 0 < m) {v : Fin m → Plane}
    (hv : ∀ k, ‖v k‖ ≤ 1/(m:ℝ)) : LipschitzWith 1 (polygonPath v) := by
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have directed (t u : Time) (htu : t.val ≤ u.val) :
      dist (polygonPath v u) (polygonPath v t) ≤ u.val-t.val := by
    let d (k : Fin m) := ramp ((m:ℝ)*u.val) k.val-ramp ((m:ℝ)*t.val) k.val
    have hd (k : Fin m) : 0 ≤ d k :=
      sub_nonneg.mpr (ramp_mono (mul_le_mul_of_nonneg_left htu mp.le) _)
    have sub : polygonPath v u-polygonPath v t = ∑ k, d k • v k := by
      simp only [polygonPath,d,sub_smul,Finset.sum_sub_distrib]
    rw [dist_eq_norm,sub]
    calc
      _ ≤ ∑ k, ‖d k • v k‖ := norm_sum_le _ _
      _ ≤ ∑ k, d k*(1/(m:ℝ)) := Finset.sum_le_sum (fun k _ => by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hd k)]
        exact mul_le_mul_of_nonneg_left (hv k) (hd k))
      _ = u.val-t.val := by
        rw [← Finset.sum_mul]
        simp only [d,Finset.sum_sub_distrib,ramp_sum_in_time]
        field_simp
  apply LipschitzWith.of_dist_le_mul
  intro t u
  rw [NNReal.coe_one,one_mul]
  change dist (polygonPath v t) (polygonPath v u) ≤ |t.val-u.val|
  rcases le_total u.val t.val with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact directed u t h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,dist_comm]
    exact directed t u h

theorem ramp_integer (j k : ℕ) : ramp (j:ℝ) k = if k < j then 1 else 0 := by
  rw [ramp_eq]
  split
  · rename_i h
    have h' : (k:ℝ)+1 ≤ j := by exact_mod_cast h
    rw [max_eq_right (by linarith),min_eq_left (by linarith)]
  · rename_i h
    have h' : (j:ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_gt h
    rw [max_eq_left (by linarith),min_eq_right (by norm_num)]

theorem polygon_sample {m : ℕ} (hm : 0 < m) (v : Fin m → Plane) (j : Fin (m+1)) :
    polygonPath v (sample m j) = ∑ k : Fin m, if k.val < j.val then v k else 0 := by
  have h : (m:ℝ)*(sample m j).val = j.val := by
    change (m:ℝ)*((j.val:ℝ)/m)=j.val
    field_simp [show (m:ℝ)≠0 by exact_mod_cast hm.ne']
  unfold polygonPath
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  rw [ramp_integer]
  split <;> simp

end MoserWorm.RationalTests

#print axioms MoserWorm.RationalTests.polygon_lipschitz
#print axioms MoserWorm.RationalTests.polygon_sample
