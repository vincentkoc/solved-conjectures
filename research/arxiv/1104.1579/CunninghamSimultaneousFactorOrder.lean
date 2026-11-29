import CunninghamPrivateFactorDensity
import CunninghamPrivateFactorSurplus
import CunninghamPrivateMassUpper

/-! At almost every ordinary prime seed, all positive sites up to any
sub-log-log depth have asymptotically log log X distinct prime factors.
Already the divisors exclusive to a single site attain the lower bound. -/
namespace CunninghamChain.PrivateFactors
open Finset Filter Real Topology Asymptotics PrimeSeedSieve ElliottHalberstamConjecture
open scoped Classical
noncomputable section

private theorem surplus_anti (x H : ℕ) {a b : ℝ} (le : a≤b) : surplus x H b ⊆ surplus x H a := by
  intro p hp
  unfold surplus at *
  simp only [mem_filter] at *
  obtain ⟨mem,c,j,hj,h⟩ := hp
  exact ⟨mem,c,j,hj,le.trans_lt h⟩

private theorem upper_ratio {n H P L U B δ : ℝ} (pp : 0<P) (hn : 0≤H) (lp : 1≤L)
    (un : 0≤U) (um : U≤2*L) (dp : 0<δ) (bp : B≤P)
    (bound : n*(δ*L)^2 ≤ 2*H*(P*U+(3+2*U)*B)) : n/P ≤ (18/δ^2)*(H/L) := by
  have b := mul_le_mul_of_nonneg_left bp (by positivity : 0≤3+2*U)
  have v : P*U+(3+2*U)*B ≤ 9*P*L := by nlinarith [mul_nonneg pp.le (sub_nonneg.mpr um),mul_nonneg pp.le (sub_nonneg.mpr lp)]
  have h := bound.trans (mul_le_mul_of_nonneg_left v (by positivity))
  have raw : (n*δ^2*L)*L ≤ (18*H*P)*L := by nlinarith only [h]
  have pos : 0<L := by linarith
  have reduced := (mul_le_mul_iff_left₀ pos).mp raw
  apply (div_le_iff₀ pp).mpr
  field_simp [dp.ne',pos.ne']
  nlinarith only [reduced]

theorem upper_density_of_bv (bv : PrimeSeedSieve.BombieriVinogradov)
    (H : ℕ→ℕ) (slow : (fun x => (H x:ℝ)) =o[atTop] loglogN) (ε : ℝ) (ep : 0<ε) :
    Tendsto (fun x => ((surplus x (H x) ((1+ε)*loglogN x)).card:ℝ)/x.primeCounting) atTop (𝓝 0) := by
  let δ := ε/2
  have dp : 0<δ := by dsimp [δ];positivity
  let K := log (2*exp 4)+1
  have lim : Tendsto (fun x => (18/δ^2)*((H x:ℝ)/loglogN x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=18/δ^2)).mul slow.tendsto_div_nhds_zero
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ lim
  filter_upwards [sample_size H slow,sample_mass_upper,discrepancy_small bv,
    loglog_top.eventually_ge_atTop ((K+50)/δ),loglog_top.eventually_ge_atTop K,
    loglog_top.eventually_ge_atTop 1,eventually_ge_atTop 2] with x size mass_le err big high one hx
  let L := loglogN x
  let U := mass (sampleCut x).primesLE
  have un : 0≤U := sum_nonneg (by intros;positivity)
  have up : U≤L+K := by dsimp [U,L,K];linarith
  have le : U≤2*L := by change K≤L at high;linarith
  have low : U+δ*L+(48:ℕ)+2 ≤ (1+ε)*L := by
    have hh := (div_le_iff₀ dp).mp big
    change K+50≤L*δ at hh
    dsimp [δ] at *;linarith
  have count := finite_surplus x (H x) (sampleCut x) 48 (δ*L) (mul_pos dp (by dsimp [L];linarith)) size.1 size.2
  have pp : 0<(x.primeCounting:ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero fun h => by have := Nat.primeCounting_eq_zero_iff.mp h;omega)
  have ratio := upper_ratio pp (Nat.cast_nonneg (H x)) one un le dp err count
  have sub := (Nat.cast_le (α:=ℝ)).mpr (card_le_card (surplus_anti x (H x) low))
  exact (div_le_div_of_nonneg_right sub pp.le).trans ratio

def atypical (x H : ℕ) (ε : ℝ) :=
  deficient x H ((1-ε)*loglogN x) ∪ surplus x H ((1+ε)*loglogN x)

theorem simultaneous_normal_order_of_bv (bv : PrimeSeedSieve.BombieriVinogradov)
    (H : ℕ→ℕ) (slow : (fun x => (H x:ℝ)) =o[atTop] loglogN) (ε : ℝ) (ep : 0<ε) :
    Tendsto (fun x => ((atypical x (H x) ε).card:ℝ)/x.primeCounting) atTop (𝓝 0) := by
  have lim := (private_factor_density_of_bv bv H slow ε ep).add (upper_density_of_bv bv H slow ε ep)
  rw [zero_add] at lim
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ lim
  apply Eventually.of_forall
  intro x
  simp only [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_union_le _ _

#print axioms simultaneous_normal_order_of_bv
end
end CunninghamChain.PrivateFactors
