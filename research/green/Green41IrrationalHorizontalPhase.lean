import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic

/-! # Approximating a half-integer by the horizontal phase -/

namespace Green41IrrationalHorizontalPhase

theorem approximate {δ : ℝ} (hδ : 0 < δ) :
    ∃ n m : ℤ, |3*Real.sqrt 6/7 + 2*(n:ℝ)*Real.sqrt 6 - ((m:ℝ)+1/2)| < δ := by
  have irr : Irrational (Real.sqrt 6) := by
    exact (irrational_sqrt_natCast_iff (n := 6)).2 (by
      rintro ⟨a,ha⟩
      by_cases h : a ≤ 2
      · interval_cases a <;> norm_num at ha
      · have := Nat.mul_self_le_mul_self (show 3 ≤ a by omega)
        omega)
  have hd : Dense (AddSubgroup.closure {2*Real.sqrt 6,1} : Set ℝ) := by
    apply dense_addSubgroupClosure_pair_iff.mpr
    simpa using irr.natCast_mul (m := 2) (by decide)
  obtain ⟨y,hy,hs⟩ := Metric.dense_iff.mp hd (1/2-3*Real.sqrt 6/7) δ hδ
  obtain ⟨n,m,hm⟩ := AddSubgroup.mem_closure_pair.mp hs
  rw [Metric.mem_ball,Real.dist_eq] at hy
  simp only [zsmul_eq_mul,mul_one] at hm
  refine ⟨n,-m,?_⟩
  rw [←hm] at hy
  push_cast
  convert hy using 2 <;> ring

end Green41IrrationalHorizontalPhase

#print axioms Green41IrrationalHorizontalPhase.approximate
