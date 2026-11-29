import CunninghamProjectionMomentError
import CunninghamMomentCutoff
import CunninghamMomentPrimeSavings
import CunninghamMomentOrbitSites

/-! Relative prime-sample moments of weighted, centered site counts agree
asymptotically with their independent unit model, for any fixed moment
order and any fixed root cutoff inside the distribution level. -/
namespace CunninghamChain.OrbitMoments
open Finset Filter Topology Real PrivateFactors PrimeSeedSieve ElliottHalberstamConjecture
open scoped Classical
noncomputable section

abbrev Window (H h x : ℕ) := moduli H (rootCut h x)
instance windowPrimeNeZero {H h x : ℕ} (q : Window H h x) : NeZero (q:ℕ) :=
  ⟨(Nat.prime_of_mem_primesLE (mem_filter.mp q.2).1).ne_zero⟩

theorem rootCut_level {h k x : ℕ} (hk : 4*(k+1)≤h) (xp : 1≤x) :
    (rootCut h x)^k≤⌊(x:ℝ)^(1/4:ℝ)⌋₊ := by
  apply le_trans _ (within_level k xp)
  apply Nat.pow_le_pow_left _ _
  apply Nat.floor_mono
  apply rpow_le_rpow_of_exponent_le (by exact_mod_cast xp)
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast hk

def classes (b : Bool) (i : ℕ) (q : ℕ) : Finset (ZMod q) := {residue b i q}

def truncated {ι : Type*} [Fintype ι] (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ) (H h x p : ℕ) :=
  ∑ j,a j*(siteScore H (rootCut h x) (b j) (i j) p-mass (Window H h x))

def simulated {ι : Type*} [Fintype ι] (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ) (H h x : ℕ)
    (ω : UnitDraw (Window H h x)) :=
  ∑ j,a j*(unitScore (Window H h x) (classes (b j) (i j)) ω-mass (Window H h x))

theorem truncated_transfer (bv : BombieriVinogradov) {ι : Type*} [Fintype ι]
    (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ) (H k h : ℕ) (hi : ∀ j,i j∈Icc 1 H) (hk : 4*(k+1)≤h) :
    Tendsto (fun x : ℕ => (∑ p∈x.primesLE,(truncated a b i H h x p)^k)/(x.primeCounting:ℝ)-
      unitAverage (Window H h x) (fun ω => (simulated a b i H h x ω)^k)) atTop (𝓝 0) := by
  obtain ⟨K,kn,mass_close⟩ := root_mass H (show 0<h by omega)
  let coeff := (∑ j,|a j|)^k*((1:ℝ)^k*((k:ℝ)+1)^k)
  have cn : 0≤coeff := by dsimp [coeff];positivity
  have lim := (relative_discrepancy bv k).const_mul (coeff*2^k)
  rw [mul_zero] at lim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  have top := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [rootCut_size (show 0<h by omega),mass_close,top.eventually_ge_atTop K,eventually_ge_atTop 2]
    with x sz mclose big hx
  let S := Window H h x
  let y := rootCut h x
  let μ := mass S
  let P : ℝ := x.primeCounting
  have pp : 0<P := by
    dsimp [P]
    exact_mod_cast (Nat.pos_of_ne_zero fun v => by have := Nat.primeCounting_eq_zero_iff.mp v;omega)
  have lp : 0<log (x:ℝ) := log_pos (by exact_mod_cast (by omega : 1<x))
  change K≤log (x:ℝ) at big
  have mn : 0≤μ := sum_nonneg fun _ _ => by positivity
  have upper := (abs_le.mp mclose).2
  change μ-log (log x)≤K at upper
  have muc : (1+|μ|)^k≤2^k*(log x)^k := by
    rw [←mul_pow,abs_of_nonneg mn]
    apply pow_le_pow_left₀ (by linarith) _ _
    linarith [log_le_sub_one_of_pos lp]
  have pr (q : ℕ) (mem : q∈S) : q.Prime := Nat.prime_of_mem_primesLE (mem_filter.mp mem).1
  have lo (q : ℕ) (mem : q∈S) : q≤y := (Nat.mem_primesLE.mp (mem_filter.mp mem).1).1
  have units (j : ι) (q : ℕ) (mem : q∈S) : ∀ z∈classes (b j) (i j) q,IsUnit z := by
    intro z hz
    obtain rfl := mem_singleton.mp hz
    exact residue_unit (b j) (mem_Icc.mp (hi j)).1 (mem_Icc.mp (hi j)).2 (pr q mem) (mem_filter.mp mem).2
  have bound := projection_error a μ x k y 1 S (by omega : 1≤rootCut h x) (by decide)
    pr lo (fun j => classes (b j) (i j)) units (fun _ _ _ => by simp [classes])
  let E₁ := ∑ m∈Icc 1 (y^k),E x m
  let E₂ := ∑ m∈Icc 1 ⌊(x:ℝ)^(1/4:ℝ)⌋₊,E x m
  have eb : E₁≤E₂ := sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (a:=1) (rootCut_level hk (by omega : 1≤x))) (fun m hm _ => E_nonneg x m (mem_Icc.mp hm).1)
  have en : 0≤E₁ := sum_nonneg fun m hm => E_nonneg x m (mem_Icc.mp hm).1
  let F := ∑ p∈x.primesLE,(truncated a b i H h x p)^k
  let G := unitAverage S (fun ω => (simulated a b i H h x ω)^k)
  simp only [Nat.cast_one] at bound
  change |F-P*G| ≤ (∑ j,|a j|)^k*((((1:ℝ)^k*((k:ℝ)+1)^k)*E₁)*(1+|μ|)^k) at bound
  have first : |F-P*G| ≤ coeff*(E₁*(1+|μ|)^k) := by dsimp [coeff];convert bound using 1; ring
  have raw := first.trans (mul_le_mul_of_nonneg_left (mul_le_mul eb muc (by positivity) (en.trans eb)) cn)
  change ‖F/P-G‖ ≤ coeff*2^k*((log x)^k*E₂/P)
  rw [show F/P-G=(F-P*G)/P by field_simp,Real.norm_eq_abs,abs_div,abs_of_pos pp]
  exact (div_le_div_of_nonneg_right raw pp.le).trans_eq (by ring)

#print axioms truncated_transfer
end
end CunninghamChain.OrbitMoments
