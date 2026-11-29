import CunninghamPolylogSieveDepth

/-! The exponent supplied by products of large-order primes at a polylogarithmic length. -/

namespace CunninghamChain.CyclicSieve

open Filter Real Topology

/-- A depth just below the square-root sieve level supplies every exponent
strictly below (B−1)/(4B) at a prefix length of floor(t^B). -/
theorem polylog_sieve_parameters {B δ : ℝ} (hb : 1<B) (hd : 0<δ)
    (cut : δ < (B-1)/(4*B)) :
    ∀ᶠ t : ℝ in atTop,
      let k := sites B t
      let Z := radius B t
      let r := depth B t
      let W := (k:ℝ)*log 2/(32*r*log Z)
      0<r ∧ 1≤W ∧ (((Z^r)^2:ℕ):ℝ) ≤ exp t ∧ exp (δ*t) ≤ W^r := by
  obtain ⟨e,de,eb⟩ := exists_between cut
  have bp : 0<B := by linarith
  have ep : 0<e := hd.trans de
  have gap : 0 < (B-1)-4*e*B := by
    have h := (lt_div_iff₀ (by positivity : 0<4*B)).mp eb
    nlinarith
  let c := log (log 2/32)
  have rtop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (depth_atTop bp)
  filter_upwards [radius_bounds bp,(depth_atTop bp).eventually_ge_atTop 1,
    rtop.eventually_ge_atTop (δ/(e-δ)),
    tendsto_log_atTop.eventually_ge_atTop ((2*e*log 16-c)/((B-1)-4*e*B))]
    with t h rone rlarge vlarge
  intro k Z r W
  have tp : 0<t := by linarith [h.1]
  have lz : 0<log (Z:ℝ) := h.2.1
  have rp : 0<r := rone
  have rr : 0<(r:ℝ) := by exact_mod_cast rp
  have two : 0 < log 2 := log_pos (by norm_num)
  have kp : 0<(k:ℝ) := (by positivity : 0<t^B/2).trans_le h.2.2.1
  have wp : 0<W := by dsimp only [W]; positivity
  have dreal := Nat.floor_le (show 0≤t/(2*log (Z:ℝ)) by positivity)
  have dtop := Nat.lt_floor_add_one (t/(2*log (Z:ℝ)))
  change (r:ℝ) ≤ t/(2*log (Z:ℝ)) at dreal
  change t/(2*log (Z:ℝ)) < (r:ℝ)+1 at dtop
  have appro := (le_div_iff₀ (by positivity)).mp dreal
  have cover := (div_lt_iff₀ (by positivity)).mp dtop
  have scale : (log 2/32)*(t^B/t) ≤ W := by
    change _ ≤ (k:ℝ)*log 2/(32*r*log Z)
    rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
    have prod := mul_le_mul h.2.2.1 appro (by positivity : 0≤(r:ℝ)*(2*log (Z:ℝ))) kp.le
    nlinarith only [mul_le_mul_of_nonneg_left prod two.le]
  have lw := log_le_log (by positivity) scale
  rw [log_mul (by positivity) (by positivity),log_div (rpow_pos_of_pos tp B).ne' tp.ne',log_rpow tp] at lw
  change c+(B*log t-log t) ≤ log W at lw
  have squeeze : 2*e*log (Z:ℝ) ≤ log W := by
    have v := (div_le_iff₀ gap).mp vlarge
    have z := mul_le_mul_of_nonneg_left h.2.2.2.2 (by positivity : 0≤2*e)
    change 2*e*log (Z:ℝ) ≤ _ at z
    nlinarith only [v,z,lw]
  have ratio := (div_le_iff₀ (sub_pos.mpr de)).mp rlarge
  change δ ≤ (r:ℝ)*(e-δ) at ratio
  have exponent : δ*t ≤ log W*r := by
    have h₁ := mul_le_mul_of_nonneg_left cover.le hd.le
    have h₂ := mul_le_mul_of_nonneg_right squeeze rr.le
    have h₃ := mul_le_mul_of_nonneg_right ratio lz.le
    nlinarith only [h₁,h₂,h₃]
  refine ⟨rp,(log_nonneg_iff wp).mp ((by positivity : 0≤2*e*log (Z:ℝ)).trans squeeze),?_,?_⟩
  · have zp : 0 < (Z:ℝ) := by
      change 0 < ((16*k^2:ℕ):ℝ)
      push_cast; positivity
    push_cast
    apply (log_le_log_iff (by positivity) (exp_pos t)).mp
    rw [log_exp,log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [appro]
  · rw [← rpow_natCast,rpow_def_of_pos wp]
    exact exp_le_exp.mpr exponent

end CunninghamChain.CyclicSieve

#print axioms CunninghamChain.CyclicSieve.polylog_sieve_parameters
