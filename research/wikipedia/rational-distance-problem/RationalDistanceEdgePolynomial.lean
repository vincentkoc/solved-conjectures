import RationalDistanceEdgeContact
import RationalDistanceEdgeHeight

/-! Polynomial dependence of the unconditional denominator cutoff on the edge strip. -/

set_option pp.fullNames true

namespace RationalDistanceProblem.Edge

open scoped EuclideanGeometry

private theorem scale_bound {k l s K : ℤ} (hk : 0<k) (hl : 0<l) (hs : 0<s)
    (hkK : k≤K) (hlK : l≤K) (hsK : s≤3*K) :
    rungeBound s (coeff₃ k l) (coeff₂ k l) (coeff₁ k l) (coeff₀ k l) ≤ 1500000*K^12 := by
  have hK : 1≤K := by omega
  obtain ⟨_,hb,hc,hd,he⟩ := graded_bounds hk hl hkK hlK
  let D := 8*s^3
  let B := 4*s^2*coeff₃ k l
  let C := 4*s^2*coeff₂ k l-(coeff₃ k l)^2
  have hD : |D| ≤ 216*K^3 := by
    dsimp [D]
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ 8*(3*K)^3 := by gcongr
         _ = _ := by ring
  have hB : |B| ≤ 360*K^5 := by
    dsimp [B]
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤4*s^2)]
    calc _ ≤ 4*(3*K)^2*(10*K^3) := by gcongr
         _ = _ := by ring
  have tri (u v : ℤ) : |u-v| ≤ |u|+|v| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le u (-v)
  have hC : |C| ≤ 460*K^6 := by
    calc
      |C| ≤ |4*s^2*coeff₂ k l|+|(coeff₃ k l)^2| := tri _ _
      _ ≤ 4*(3*K)^2*(10*K^4)+(10*K^3)^2 := by
        rw [abs_mul,abs_of_nonneg (by positivity : 0≤4*s^2),abs_pow]
        gcongr
      _ = _ := by ring
  have hL : |D^2*coeff₁ k l-2*B*C| ≤ 797760*K^11 := by
    calc
      _ ≤ |D^2*coeff₁ k l|+|2*B*C| := tri _ _
      _ ≤ (216*K^3)^2*(10*K^5)+2*(360*K^5)*(460*K^6) := by
        simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℤ)≤2)]
        gcongr
      _ = _ := by ring
  have hJ : |D^2*coeff₀ k l-C^2| ≤ 678160*K^12 := by
    calc
      _ ≤ |D^2*coeff₀ k l|+|C^2| := tri _ _
      _ ≤ (216*K^3)^2*(10*K^6)+(460*K^6)^2 := by
        simp only [abs_mul,abs_pow]
        gcongr
      _ = _ := by ring
  change |B|+|C|+|D^2*coeff₁ k l-2*B*C|+|D^2*coeff₀ k l-C^2|+2 ≤ _
  have h₀ : 1≤K^12 := one_le_pow₀ hK
  have h₅ : K^5≤K^12 := pow_le_pow_right₀ hK (by decide)
  have h₆ : K^6≤K^12 := pow_le_pow_right₀ hK (by decide)
  have h₁₁ : K^11≤K^12 := pow_le_pow_right₀ hK (by decide)
  linarith only [hB,hC,hL,hJ,h₀,h₅,h₆,h₁₁]

theorem polynomial_cutoff (K : ℤ) :
    contactCutoff K ≤ (1500000*K.toNat^12)^2 := by
  unfold contactCutoff
  apply Finset.sup_le
  intro k hk
  apply Finset.sup_le
  intro l hl
  apply Finset.sup_le
  intro s hs
  obtain ⟨hk₀,hkK⟩ := Finset.mem_Icc.mp hk
  obtain ⟨hl₀,hlK⟩ := Finset.mem_Icc.mp hl
  obtain ⟨hs₀,hsK⟩ := Finset.mem_Icc.mp hs
  have hv := Int.toNat_le_toNat (scale_bound (by omega : 0<k) (by omega : 0<l)
    (by omega : 0<s) hkK hlK hsK)
  apply Nat.pow_le_pow_left _ 2
  rw [Int.toNat_mul (by norm_num : (0:ℤ)≤1500000) (by positivity : 0≤K^12),
    Int.toNat_pow_of_nonneg (by omega : 0≤K)] at hv
  exact hv

theorem original_polynomial (P : ℝ²) {M T u v r q x y : ℤ}
    (hx : (q:ℝ)*P 0=x) (hy : (q:ℝ)*P 1=y)
    (hwest : 0≤x) (heast : x≤q) (habove : 0<y)
    (w : Window M T q x y) (hv : 0<v) (hpyth : u^2+v^2=r^2)
    (hnear : 4*(M*T)*|v*x-u*q| ≤ q)
    (h₀ : ¬ Irrational (dist P (UnitSquareCorners 0)))
    (h₁ : ¬ Irrational (dist P (UnitSquareCorners 1)))
    (h₃ : ¬ Irrational (dist P (UnitSquareCorners 3))) :
    q.toNat ≤ max (2*v*(M*T)^2).toNat ((1500000*(M*T).toNat^12)^2) := by
  exact (original_contact P hx hy hwest heast habove w hv hpyth hnear h₀ h₁ h₃).trans
    (max_le_max_left _ (polynomial_cutoff _))

end RationalDistanceProblem.Edge

#print axioms RationalDistanceProblem.Edge.polynomial_cutoff
#print axioms RationalDistanceProblem.Edge.original_polynomial
