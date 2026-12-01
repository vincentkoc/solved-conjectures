import RationalDistanceEdgeCutoff
import RationalDistanceEdgeOriginal

/-! A computable empty neighborhood above each Pythagorean edge direction. -/

set_option pp.fullNames true

namespace RationalDistanceProblem.Edge

open scoped EuclideanGeometry

private theorem direction_forced {u v q x k l K : ℤ} (hv : 0<v) (hq : 0<q)
    (hk : 0<k) (hl : 0<l) (hkK : k≤K) (hlK : l≤K)
    (hx : 2*(k+l)*x=2*l*q+(l-k)*(k+l))
    (hnear : 4*K*|v*x-u*q| ≤ q) (hlarge : 2*v*K^2<q) : v*l=u*(k+l) := by
  let t := v*l-u*(k+l)
  have hid : 2*t*q=2*(k+l)*(v*x-u*q)-v*(l-k)*(k+l) := by
    dsimp [t]; linear_combination -v*hx
  have hK : 0≤K := by omega
  have hkl : |l-k| ≤ K := abs_le.mpr ⟨by omega,by omega⟩
  have h₁ : |2*(k+l)*(v*x-u*q)| ≤ q := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*(k+l))]
    exact (mul_le_mul_of_nonneg_right (by omega : 2*(k+l)≤4*K) (abs_nonneg _)).trans hnear
  have h₂ : |v*(l-k)*(k+l)| ≤ 2*v*K^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hv.le,abs_of_nonneg (by omega : 0≤k+l)]
    calc
      _ ≤ v*K*(2*K) := by gcongr; omega
      _ = _ := by ring
  by_contra! hn
  have ht : t≠0 := sub_ne_zero.mpr hn
  have hc : 2*q ≤ |2*t*q| := by
    rw [abs_mul,abs_mul,abs_of_nonneg hq.le, abs_of_nonneg (by norm_num : (0:ℤ)≤2)]
    nlinarith [mul_nonneg (show 0≤|t|-1 by linarith [Int.one_le_abs ht]) hq.le]
  rw [hid] at hc
  have ht' : |2*(k+l)*(v*x-u*q)-v*(l-k)*(k+l)| ≤
      |2*(k+l)*(v*x-u*q)|+|v*(l-k)*(k+l)| := by
    simpa only [sub_eq_add_neg,abs_neg] using
      abs_add_le (2*(k+l)*(v*x-u*q)) (-(v*(l-k)*(k+l)))
  linarith only [hc,ht',h₁,h₂,hlarge]

private theorem direction_square {u v r k l : ℤ} (hv : 0<v) (hpyth : u^2+v^2=r^2)
    (h : v*l=u*(k+l)) : IsSquare (coeff₄ k l) := by
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(r:ℚ)*(k+l)/v,?_⟩
  have hvr : (v:ℚ)≠0 := by exact_mod_cast hv.ne'
  have hp : (u:ℚ)^2+v^2=r^2 := by exact_mod_cast hpyth
  have he : (v:ℚ)*l=u*(k+l) := by exact_mod_cast h
  unfold coeff₄
  push_cast
  field_simp
  linear_combination (v*l+u*(k+l))*he+(k+l)^2*hp

/-- Uniform bound for a neighborhood of any direction with rational distance to the opposite corner. -/
theorem original_contact (P : ℝ²) {M T u v r q x y : ℤ}
    (hx : (q:ℝ)*P 0=x) (hy : (q:ℝ)*P 1=y)
    (hwest : 0≤x) (heast : x≤q) (habove : 0<y)
    (w : Window M T q x y) (hv : 0<v) (hpyth : u^2+v^2=r^2)
    (hnear : 4*(M*T)*|v*x-u*q| ≤ q)
    (h₀ : ¬ Irrational (dist P (UnitSquareCorners 0)))
    (h₁ : ¬ Irrational (dist P (UnitSquareCorners 1)))
    (h₃ : ¬ Irrational (dist P (UnitSquareCorners 3))) :
    q.toNat ≤ max (2*v*(M*T)^2).toNat (contactCutoff (M*T)) := by
  obtain ⟨a,b,z,h,hz⟩ := original_grid P hx hy hwest heast habove h₀ h₁ h₃
  obtain ⟨hk,hl,_,_⟩ := gaps h
  obtain ⟨hkK,hlK⟩ := window_gaps h w
  rcases le_or_gt q (2*v*(M*T)^2) with hq | hq
  · exact (Int.toNat_le_toNat hq).trans (le_max_left ..)
  · have hd := direction_forced hv w.denominator hk hl hkK.2 hlK.2 (horizontal_identity h) hnear hq
    exact (square_cutoff h hz hkK.2 hlK.2 (direction_square hv hpyth hd)).trans (le_max_right ..)

end RationalDistanceProblem.Edge

#print axioms RationalDistanceProblem.Edge.original_contact
