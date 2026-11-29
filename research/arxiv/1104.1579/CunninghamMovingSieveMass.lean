import CunninghamSubpowerWindows
import CunninghamSharpProgressionCount
import CunninghamFullWidthProductBound

/-! Uniform lower bounds for the moving Euler product and the resulting
prime progression mass, sufficient to absorb Bombieri–Vinogradov errors. -/
namespace CunninghamChain.PrimeModulusSieve
open Finset Filter Real
open scoped Topology
noncomputable section

def progressionMass (x H z W : ℕ) (B : (q : ℕ) → Finset (ZMod q)) : ℝ :=
  (x.primeCounting:ℝ)/W.totient * partialDensity H z B

theorem eventual_mass_lower {H k W : ℕ} (hH : 0<H) (wide : 8*k^2≤H) (wp : 0<W)
    (B : (q : ℕ) → Finset (ZMod q)) (width : ∀ q, q.Prime → H<q → (B q).card≤k) :
    ∃ c > (0:ℝ), ∀ᶠ x : ℕ in atTop, ∀ z ≤ x,
      c*x/(log x)^(k+1) ≤ progressionMass x H z W B := by
  let L := 2*exp 4
  have lp : 0<L := by dsimp [L];positivity
  have phi : 0<(W.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr wp
  let c := 1/(8*W.totient*L^k)
  have cp : 0<c := by dsimp [c];positivity
  refine ⟨c,cp,?_⟩
  filter_upwards [prime_count_log_lower,prime_euler_product_log_bounds,eventually_ge_atTop 2] with x cnt mer hx
  intro z zx
  let T := z.primesLE \ H.primesLE
  have sub : T ⊆ x.primesLE := fun q h => Nat.primesLE_mono zx (mem_sdiff.mp h).1
  have above {q} (h : q∈T) : H<q :=
    lt_of_not_ge (fun le => (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨le,Nat.prime_of_mem_primesLE (sub h)⟩))
  have main := normalized_product H k x hH wide T sub (fun _ h => above h) (fun q => (B q).card)
    (fun q h => width q (Nat.prime_of_mem_primesLE (sub h)) (above h))
  change 1/2 ≤ partialDensity H z B*(mertensProduct x)^k at main
  have xl : 0<log (x:ℝ) := log_pos (by exact_mod_cast (show 1<x by omega))
  have mert : mertensProduct x ≤ L*log (x:ℝ) := mer.2
  have small : (1/2:ℝ)/(L*log x)^k ≤ partialDensity H z B :=
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos (mertens_pos x) k)
      (pow_le_pow_left₀ (mertens_pos x).le mert k)).trans ((div_le_iff₀ (pow_pos (mertens_pos x) k)).mpr main)
  have count : (x:ℝ)/(4*log x) ≤ x.primeCounting := (div_le_iff₀ (by positivity)).mpr (by linarith only [cnt])
  calc
    _ = ((x:ℝ)/(4*log x))/W.totient * ((1/2)/(L*log x)^k) := by
      dsimp only [c];rw [mul_pow,pow_succ];field_simp;ring
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right count phi.le) small (by positivity) (by positivity)

theorem absorb_moving_error (k : ℕ) {c C ε : ℝ} (cp : 0<c) (Cp : 0<C) (ep : 0<ε) :
    ∀ᶠ x : ℕ in atTop, (2*log x+1)*(C*x/(log x)^(k+4)) ≤ ε*(c*x/(log x)^(k+1)) := by
  have lt := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lt.eventually_ge_atTop 1,lt.eventually_ge_atTop (3*C/(ε*c))] with x one big
  let l := log (x:ℝ)
  change 1≤l at one
  have lp : 0<l := by linarith
  have bound : 3*C≤l*(ε*c) := (div_le_iff₀ (mul_pos ep cp)).mp big
  change (2*l+1)*(C*x/l^(k+4)) ≤ ε*(c*x/l^(k+1))
  have scaled : (2*l+1)*C ≤ ε*c*l^3 := by
    have l2 : l≤l^2 := le_self_pow₀ one (by decide)
    have z := mul_le_mul_of_nonneg_right (by linarith only [one] : 2*l+1 ≤ 3*l) Cp.le
    have step := mul_le_mul_of_nonneg_left bound lp.le
    have tail := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l2 lp.le) (mul_pos ep cp).le
    nlinarith only [z,step,tail]
  rw [show k+4=k+1+3 by omega,pow_add]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right scaled (Nat.cast_nonneg (α:=ℝ) x)]

#print axioms eventual_mass_lower
#print axioms absorb_moving_error
end
end CunninghamChain.PrimeModulusSieve
