import CunninghamFullWidthProductBound
import CunninghamSharpProgressionCount

/-! A Mertens bound at the sieve cutoff and Chebyshev's upper estimate supply
one logarithmic factor for the prime seed and one for each forbidden unit. -/
namespace CunninghamChain.PrimeModulusSieve
open Filter Real
open scoped Topology
noncomputable section

theorem upper_comparison (H k L : ℕ) (lp : 0<L) {C : ℝ} (cp : 0<C) :
    ∃ K > (0:ℝ), ∀ᶠ x : ℕ in atTop, ∀ Z : ℕ,
      0 < Z → x ≤ Z^(2*L) → log ((Z:ℝ)+1) ≤ mertensProduct Z →
      2*x.primeCounting*(mertensProduct H/mertensProduct Z)^k+C*x/log x^(k+1) ≤
        K*x/log x^(k+1) := by
  let b := log 4+1
  have bp : 0<b := by dsimp [b];positivity
  let t := mertensProduct H*(2*(L:ℝ))
  have tp : 0<t := by dsimp [t];exact mul_pos (mertens_pos H) (by positivity)
  refine ⟨2*b*t^k+C,by positivity,?_⟩
  have cheb := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  filter_upwards [cheb,eventually_ge_atTop 2] with x ch hx
  intro Z zp xz hm
  have xl : 0<log (x:ℝ) := log_pos (by exact_mod_cast (show 1<x by omega))
  have xc : (x.primeCounting:ℝ) ≤ b*x/log x := by simpa only [Nat.floor_natCast] using ch
  have zl := log_le_log (by exact_mod_cast (show 0<x by omega) : (0:ℝ)<x)
    (by exact_mod_cast xz : (x:ℝ) ≤ ((Z:ℝ)^(2*L)))
  rw [log_pow,Nat.cast_mul,Nat.cast_ofNat] at zl
  have zlog : log (Z:ℝ) ≤ mertensProduct Z :=
    (log_le_log (by exact_mod_cast zp) (by linarith : (Z:ℝ)≤Z+1)).trans hm
  have cut := zl.trans (mul_le_mul_of_nonneg_left zlog (by positivity))
  have ratio : mertensProduct H/mertensProduct Z ≤ t/log x := by
    apply (div_le_div_iff₀ (mertens_pos Z) xl).mpr
    dsimp [t]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left cut (mertens_pos H).le
      _ = _ := by ring
  have upper := mul_le_mul xc (pow_le_pow_left₀ (div_nonneg (mertens_pos H).le (mertens_pos Z).le) ratio k)
    (pow_nonneg (div_nonneg (mertens_pos H).le (mertens_pos Z).le) k) (by positivity)
  calc
    _ ≤ 2*((b*x/log x)*(t/log x)^k)+C*x/log x^(k+1) := by linarith only [upper]
    _ = _ := by rw [div_pow,pow_succ];field_simp

#print axioms upper_comparison
end
end CunninghamChain.PrimeModulusSieve
