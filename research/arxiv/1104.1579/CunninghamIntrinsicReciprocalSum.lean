import CunninghamExceptionalDyadicWeights

/-! Exceptional seeds at their own logarithmic scale have finite reciprocal sum. -/
namespace CunninghamChain.OrbitConcentration
open Finset Filter Real Topology PrivateFactors PrimeSeedSieve
open scoped Classical
noncomputable section

private theorem dyadic_summable {f : ℕ→ℝ} (nn : ∀ n,0≤f n)
    (hs : Summable fun j : ℕ => ∑ n∈Ico (2^j) (2^(j+1)),f n) : Summable f := by
  let g := fun j : ℕ => ∑ n∈Ico (2^j) (2^(j+1)),f n
  have part (j : ℕ) : ∑ n∈range (2^j),f n=f 0+∑ k∈range j,g k := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,←add_assoc,←ih]
      exact (sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ j))).symm
  apply summable_of_sum_range_le (c:=f 0+∑' k,g k) nn
  intro n
  calc
    _ ≤ ∑ i∈range (2^n),f i := sum_le_sum_of_subset_of_nonneg (range_mono Nat.lt_two_pow_self.le) (fun i _ _ => nn i)
    _ = _ := part n
    _ ≤ _ := add_le_add le_rfl (hs.sum_le_tsum _ (fun _ _ => sum_nonneg (fun i _ => nn i)))

theorem reciprocal_exceptions_of_bv (bv : BombieriVinogradov) (A : ℕ) {δ : ℝ} (dp : 0<δ) :
    Summable (exceptionalWeight A (1/2+δ)) := by
  let t : ℝ := 1/2+δ/2
  have tp : 0<t := by dsimp [t];linarith
  have st : t<1/2+δ := by dsimp [t];linarith
  obtain ⟨C,cp,concentration⟩ := polylog_concentration_of_bv bv A 2 (by linarith : 0<δ/2)
  obtain ⟨B,bp,pi⟩ := counting_scale
  let D := 8*C*B/log 2
  have lg : 0<log (2:ℝ) := log_pos (by norm_num)
  have top : Tendsto (fun n : ℕ => (2:ℕ)^(n+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))).comp (tendsto_add_atTop_nat 1)
  apply dyadic_summable (fun p => exceptionalWeight_nonneg A p _)
  apply (logarithmic_majorant.mul_left D).of_norm_bounded_eventually_nat
  filter_upwards [block_count A tp st,dyadic_logs,top.eventually concentration,top.eventually pi,
    top.eventually (loglog_top.eventually_ge_atTop 1),top.eventually (Nat.tendsto_primeCounting.eventually_gt_atTop 0),
    eventually_ge_atTop 2] with n block logs counts pbound lp primepos hn
  let x := (2:ℕ)^(n+1)
  let L := loglogN x
  let P : ℝ := x.primeCounting
  have pp : 0<P := by dsimp [P,x];exact_mod_cast primepos
  have lp' : 0<L := by change 1≤L at lp;linarith
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨logn,lx,ll⟩ := logs
  have expEq : (x:ℝ)=2*(2:ℝ)^n := by dsimp [x];push_cast;ring
  have fh : (intrinsicHeight A x:ℝ)≤L^A := Nat.floor_le (pow_nonneg lp'.le _)
  let count := ((outliers x (intrinsicHeight A x) (L^t)).card:ℝ)
  have cnt := (div_le_div_iff₀ pp (pow_pos lp' 2)).mp (counts (intrinsicHeight A x) fh)
  change count*L^2 ≤ C*P at cnt
  change P*log x≤B*(x:ℝ) at pbound
  have rt : (n:ℝ)*log 2*(log n)^2 ≤ 4*(L^2*log x) := by
    have sq := pow_le_pow_left₀ (by linarith : 0≤ log (n:ℝ)/2) ll 2
    change (log (n:ℝ)/2)^2≤L^2 at sq
    change (n:ℝ)*log 2≤log (x:ℝ) at lx
    have u := mul_le_mul lx sq (sq_nonneg _) ((mul_pos npos lg).le.trans lx)
    nlinarith only [u]
  let g := ∑ p∈Ico (2^n) x,exceptionalWeight A (1/2+δ) p
  have gn : 0≤g := sum_nonneg fun p _ => exceptionalWeight_nonneg A p _
  change ‖g‖≤D*(1/((n:ℝ)*(log n)^2))
  rw [Real.norm_eq_abs,abs_of_nonneg gn]
  apply block.trans
  change count/(2:ℝ)^n≤D*(1/((n:ℝ)*(log n)^2))
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),show D=8*C*B/log 2 from rfl,div_mul_eq_mul_div,le_div_iff₀ lg]
  have cb := mul_le_mul_of_nonneg_right cnt (by change 0≤ log (x:ℝ);exact (mul_pos npos lg).le.trans lx)
  have pb := mul_le_mul_of_nonneg_left pbound cp.le
  have wb := mul_le_mul_of_nonneg_left rt (by dsimp [count];positivity : 0≤count)
  conv at pb => rhs;rw [expEq]
  nlinarith only [cb,pb,wb]

#print axioms reciprocal_exceptions_of_bv
end
end CunninghamChain.OrbitConcentration
