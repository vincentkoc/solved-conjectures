import Erdos722JointClassLocalLimit
import Erdos722UnmarkedCoreSurvival

/-! # A uniform local limit on the entire lattice of attainable group statistics -/
namespace Erdos722.UnmarkedClassLaw
open ConjugacyCensus ConjugacyMultiplicity Filter FourPoint QuadCompletion QuadSwitch
  LatinFillings MaximalMotions SlopeCensus SteinerConjugacy
open scoped Topology
noncomputable section
attribute [local instance] cubeOrder cubeDec

def scale (d : ℕ) : ℝ := (1/108:ℝ)/((Nat.card (Slice d):ℝ)/(d:ℝ)^5)

def uniformError (d : ℕ) : ℝ :=
  (errorAllowance d:ℝ)/(d:ℝ)^3*|scale d|+|scale d-40/3|

theorem uniformError_limit : Tendsto uniformError atTop (𝓝 0) := by
  have ht : Tendsto scale atTop (𝓝 (40/3:ℝ)) := by
    have h := (tendsto_const_nhds (x:=(1/108:ℝ))).div class_limit (by norm_num)
    convert h using 1
    · rfl
    · norm_num
  unfold uniformError
  simpa only [sub_self,abs_zero,zero_mul,add_zero] using (allowance_limit.mul ht.abs).add (ht.sub_const (40/3)).abs

theorem profile_unit {d : ℕ} (hd : 0<d) (k s : ℕ) :
    |profile ((k:ℝ)/d) ((s:ℝ)/d)^3|≤1 := by
  rw [←scaled_residual hd,abs_of_nonneg (by positivity)]
  have nr : residual (d-k) s≤d := by dsimp [ConjugacyMultiplicity.residual];omega
  have h : (residual (d-k) s:ℝ)/d≤1 := (div_le_one (by exact_mod_cast hd)).mpr (by exact_mod_cast nr)
  simpa using pow_le_pow_left₀ (by positivity) h 3

/-- One explicit vanishing error, independent of both ranks, the gauge and the offsets. -/
theorem uniform_class_bound {d : ℕ} (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (k s : ℕ) :
    |(d:ℝ)^2*levelProbability hd g u k s-(40/3:ℝ)*profile ((k:ℝ)/d) ((s:ℝ)/d)^3|≤uniformError d := by
  let a : ℝ := 108*levelSize d k s/(d:ℝ)^3
  let b := profile ((k:ℝ)/d) ((s:ℝ)/d)^3
  let e : ℝ := errorAllowance d/(d:ℝ)^3
  have hp : 0<d := by omega
  have nz : (d:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hp)
  have hab : |a-b|≤e := by
    obtain ⟨lo,hi⟩ := joint_error d k s
    have h₁ : (residual (d-k) s:ℝ)^3≤108*levelSize d k s+errorAllowance d := by exact_mod_cast lo
    have h₂ : 108*(levelSize d k s:ℝ)≤(residual (d-k) s:ℝ)^3+errorAllowance d := by exact_mod_cast hi
    dsimp [a,b,e]
    rw [←scaled_residual hp,div_pow,←sub_div,abs_div,abs_of_nonneg (by positivity : 0≤(d:ℝ)^3)]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)
  have prob : (d:ℝ)^2*levelProbability hd g u k s=a*scale d := by
    rw [levelProbability,actual_level,number,Nat.card_congr (conjugacyClasses hd g u)]
    dsimp [a,scale]
    field_simp
  change |(d:ℝ)^2*levelProbability hd g u k s-(40/3:ℝ)*b|≤e*|scale d|+|scale d-40/3|
  rw [prob,show a*scale d-40/3*b=(a-b)*scale d+b*(scale d-40/3) by ring]
  calc _ ≤ |(a-b)*scale d|+|b*(scale d-40/3)| := abs_add_le _ _
       _ ≤ _ := by
         rw [abs_mul,abs_mul]
         have hb : |b|≤1 := profile_unit hp k s
         simpa only [one_mul] using add_le_add (mul_le_mul_of_nonneg_right hab (abs_nonneg _))
           (mul_le_mul_of_nonneg_right hb (abs_nonneg (scale d-40/3)))

theorem uniform_class_local_limit (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ d : ℕ in atTop, ∀ (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (k s : ℕ),
      |(d:ℝ)^2*levelProbability hd g u k s-(40/3:ℝ)*profile ((k:ℝ)/d) ((s:ℝ)/d)^3|<ε := by
  filter_upwards [uniformError_limit.eventually_lt_const hε] with d h hd g u k s
  exact (uniform_class_bound hd g u k s).trans_lt h

#print axioms uniformError_limit
#print axioms profile_unit
#print axioms uniform_class_bound
#print axioms uniform_class_local_limit
end
end Erdos722.UnmarkedClassLaw
