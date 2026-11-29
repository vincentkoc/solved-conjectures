import CunninghamPolylogHeight
import CunninghamMovingOrbitTests

/-! High-moment concentration for all factor counts through polynomial
heights in log log x, with an arbitrary inverse-power exceptional bound. -/
namespace CunninghamChain.OrbitConcentration
open Finset Filter Topology Real OrbitMoments PrivateFactors PrimeSeedSieve
open scoped Classical
noncomputable section

private theorem scale_bound (A J K : ℕ) {δ L H F : ℝ} (lp : 1≤L) (hn : H≤L^A)
    (fn : 0≤F) (gap : (A:ℝ)+J≤2*K*δ) :
    4*H*F*L^K/(L^(1/2+δ)/2)^(2*K) ≤ 4*F*2^(2*K)/L^J := by
  have pos : 0<L := by linarith
  have powers : L^A*L^K*L^J≤(L^(1/2+δ))^(2*K) := by
    rw [←pow_add,←pow_add,←rpow_natCast,←rpow_mul_natCast pos.le]
    apply rpow_le_rpow_of_exponent_le lp
    push_cast
    linarith
  rw [div_pow,div_div_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (4*F*2^(2*K))*(L^A*L^K*L^J) := by
      calc
        _ = (4*F*2^(2*K))*(H*L^K*L^J) := by ring
        _ ≤ _ := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left powers (by positivity)

theorem polylog_concentration_of_bv (bv : BombieriVinogradov) (A J : ℕ) {δ : ℝ} (dp : 0<δ) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ x : ℕ in atTop,∀ H : ℕ,(H:ℝ)≤(loglogN x)^A →
      ((outliers x H ((loglogN x)^(1/2+δ))).card:ℝ)/x.primeCounting ≤ C/(loglogN x)^J := by
  obtain ⟨K,kg⟩ := exists_nat_gt (((A:ℝ)+J)/(2*δ))
  have gap : (A:ℝ)+J≤2*K*δ := by
    have h := (div_lt_iff₀ (by positivity : 0<2*δ)).mp kg
    linarith
  let h := 4*(2*K+1)
  let D := 2*(2*h+1)
  let s : ℝ := 1/2+δ
  have sp : 0<s := by dsimp [s];linarith
  have hp : 0<h := by dsimp [h];omega
  obtain ⟨B,bn,means⟩ := moving_root_mass hp
  have fp : 0< momentConstant K := by unfold momentConstant;positivity
  refine ⟨4*momentConstant K*2^(2*K),by positivity,?_⟩
  filter_upwards [simultaneous_markov bv K,rootCut_size hp,moving_site_size A hp,means,
    height_center A sp (B+(D:ℝ)+2),loglog_top.eventually_ge_atTop 1] with x est sz size mean center lp
  intro H height
  let L := loglogN x
  let W := L^s
  let y := rootCut h x
  have wp : 0<W := rpow_pos_of_pos (by change 0<loglogN x;linarith) s
  have cl := center H height
  have lo := (mean H).1
  have up := (mean H).2
  have lg : 0≤log (2*(H:ℝ)+1) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) H])
  have inc := test_cover x H y D W sz.1 (size H height) (by
    change B+(D:ℝ)+2+log (2*(H:ℝ)+1)<W/2 at cl
    linarith [Nat.cast_nonneg (α:=ℝ) D]) (by
      change B+(D:ℝ)+2+log (2*(H:ℝ)+1)<W/2 at cl
      linarith)
  have count := est (tests H) (testModuli H y) testRoot (W/2) (by linarith)
    (fun z _ => test_subset H y z) (fun _ hz _ hq => test_unit H y hz hq)
  rw [test_card,Nat.cast_mul,Nat.cast_ofNat] at count
  change ((outliers x H W).card:ℝ)/x.primeCounting≤_
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card inc)) (Nat.cast_nonneg (α:=ℝ) x.primeCounting)).trans
  exact count.trans (scale_bound A J K lp height fp.le gap)

#print axioms polylog_concentration_of_bv
end
end CunninghamChain.OrbitConcentration
