import HosoyaCompressedReturn

/-! Many upper Hosoya terms in every long interval have a large least prime factor. -/
namespace Arxiv.«2211.10788».RoughReturns
open Filter Real Finset
open scoped Topology

noncomputable def roughScale (X : ℕ) : ℝ :=
  log X * log (log X) / (1+log (log (log X)))

private theorem coefficient_growth {c : ℝ} (hc : 0<c) :
    ∀ᶠ v : ℝ in atTop, 2*(1+log v) ≤ c*v := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound (show 0<c/4 by positivity),
    eventually_ge_atTop (4/c),eventually_ge_atTop (1:ℝ)] with v hv h vpos
  have a : 4 ≤ v*c := (div_le_iff₀ hc).mp h
  have lpos := Real.log_nonneg vpos
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg lpos,abs_of_nonneg (by linarith : 0≤v)] at hv
  nlinarith only [a,hv]

theorem rough_multiples_in_windows {ε : ℝ} (ep : 0<ε) (ele : ε≤1) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop, ∃ M : ℕ,
      0<M ∧ (M:ℝ)≤(X:ℝ)^ε ∧ ∀ n, M∣n → ∀ p, p.Prime → p∣lucasFibonacciSum n →
        c*roughScale X < p := by
  let C := compressionConstant
  have cp : 0<C := by dsimp [C,compressionConstant,periodConstant,averageConstant];positivity
  let c := ε/(4*(1+C))
  have hc : 0<c := by dsimp [c];positivity
  have cl : c≤1 := (div_le_one (by positivity : 0<4*(1+C))).mpr (by linarith)
  have ce : 2*C*c≤ε := by
    dsimp [c];field_simp
    nlinarith only [ep, mul_nonneg ep.le cp.le]
  refine ⟨c,hc,?_⟩
  have tu := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have tv := Real.tendsto_log_atTop.comp tu
  filter_upwards [tu.eventually_ge_atTop ((2:ℝ)^128), tv.eventually_ge_atTop 1,
    tv.eventually (coefficient_growth hc),eventually_ge_atTop (1:ℕ)] with X hu hv grow xpos
  let u := log (X:ℝ)
  let v := log u
  let w := log v
  change (2:ℝ)^128 ≤ u at hu
  change 1≤v at hv
  change 2*(1+w) ≤ c*v at grow
  have up : 1≤u := by linarith only [hu,show (1:ℝ)≤2^128 by norm_num]
  have wp : 0≤w := Real.log_nonneg hv
  have dp : 0<1+w := by linarith
  let target := c*u*v/(1+w)
  let y := ⌊target⌋₊
  have double : 2*u≤target := (le_div_iff₀ dp).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left grow (show 0≤u by linarith)])
  have floorlo := Nat.lt_floor_add_one target
  have lower : u≤(y:ℝ) := by change target<(y:ℝ)+1 at floorlo;linarith
  have start : 2^128≤y := by exact_mod_cast hu.trans lower
  have floorhi : (y:ℝ)≤target := Nat.floor_le (by dsimp [target];positivity)
  have vu : v≤u := (Real.log_le_sub_one_of_pos (by linarith : 0<u)).trans (by linarith)
  have upper : (y:ℝ) ≤ u^2 := by
    apply floorhi.trans; apply (div_le_iff₀ dp).mpr
    have a := mul_le_mul_of_nonneg_right cl (show 0≤u*v by positivity)
    nlinarith only [a,mul_le_mul_of_nonneg_left vu (show 0≤u by linarith),mul_nonneg (sq_nonneg u) wp]
  have ly : v ≤ log y := Real.log_le_log (by linarith : 0<u) lower
  have ly' : log y ≤ 2*v := by
    have e := Real.log_le_log (by linarith : 0<(y:ℝ)) upper
    simpa only [Real.log_pow,Nat.cast_ofNat,v] using e
  have lly : 1+log (log y) ≤ 2*(1+w) := by
    have e := Real.log_le_log (by linarith : 0<log (y:ℝ)) ly'
    rw [Real.log_mul (by norm_num) (by linarith : v≠0)] at e
    change log (log (y:ℝ))≤log 2+w at e
    linarith only [e,Real.log_two_lt_d9,wp]
  obtain ⟨M,mp,compressed,avoid⟩ := compressed_return y start
  change log (M:ℝ)*log (y:ℝ) ≤ C*y*(1+log (log (y:ℝ))) at compressed
  have first := mul_le_mul_of_nonneg_left lly (show 0≤C*(y:ℝ) by positivity)
  have raw := (le_div_iff₀ dp).mp floorhi
  have second := mul_le_mul_of_nonneg_left raw (show 0≤2*C by positivity)
  have third := mul_le_mul_of_nonneg_right ce (show 0≤u*v by positivity)
  have fourth := mul_le_mul_of_nonneg_left ly (show 0≤ε*u by positivity)
  have times : log (M:ℝ)*log (y:ℝ) ≤ (ε*u)*log (y:ℝ) := by
    nlinarith only [compressed,first,second,third,fourth]
  have bound := le_of_mul_le_mul_right times (show 0<log (y:ℝ) by linarith only [ly,hv])
  refine ⟨M,mp,?_,?_⟩
  · rw [Real.rpow_def_of_pos (by exact_mod_cast xpos : 0<(X:ℝ))];rw [←Real.log_le_iff_le_exp (by exact_mod_cast mp)]
    simpa only [u,mul_comm] using bound
  · intro n dv p hp hit
    have missing : y<p := by by_contra! le;exact avoid n dv p le hp hit
    have val : target < (p:ℝ) := Nat.floor_lt' (by omega : p≠0) |>.mp missing
    simpa only [roughScale,target,u,v,w,mul_div_assoc,mul_assoc] using val

#print axioms rough_multiples_in_windows
end Arxiv.«2211.10788».RoughReturns
