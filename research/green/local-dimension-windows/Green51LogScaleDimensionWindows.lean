import Green51MovingDimensionWindows
import Green51LongCorrectionRuns

/-! # Uniform density in windows longer than the logarithmic scale -/

open scoped Pointwise

open Filter Green51CircuitQuantization
open scoped Topology
namespace Green51CorrectionDistribution

theorem large_power {d : ℕ} (hd : 16≤ d) : 128*(d+1)≤ 2^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [pow_succ];omega

theorem dyadic_fraction {d X W r : ℕ} (hd : 16≤ d) (scale : 2^d≤ X)
    (rr : r≤ 2*d) (wp : 0< W) :
    ((localRare X W (2*d-r)).card:ℝ)/W≤ 90*((d:ℝ)+1)/W+
      720*(((d:ℝ)+1)/2^r)*(1+90*((d:ℝ)+1)/W) := by
  let T := 2*d-r
  let A := widthFactor T
  have tcap : T≤ 2*d := Nat.sub_le _ _
  have reserve := large_power hd
  have big : 2*radius T≤ X := by dsimp [radius];omega
  have cap : A≤ 90*(d+1) := by dsimp [A,widthFactor,radius];omega
  have realcap : (A:ℝ)≤ 90*((d:ℝ)+1) := by exact_mod_cast cap
  have xpos : 0< (X:ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by positivity : 0< 2^d) scale)
  have realw : 0< (W:ℝ) := by exact_mod_cast wp
  have pow : (2:ℝ)^T*2^r≤ (X:ℝ)^2 := by
    have id : T+r=2*d := Nat.sub_add_cancel rr
    have sq : (2:ℕ)^T*2^r≤ X^2 := by
      rw [←pow_add,id,show 2*d=d+d by omega,pow_add,pow_two]
      exact Nat.mul_le_mul scale scale
    exact_mod_cast sq
  have key : (A:ℝ)*2^T/(X:ℝ)^2≤ 90*((d:ℝ)+1)/2^r := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have p := mul_le_mul_of_nonneg_left pow (Nat.cast_nonneg A)
    have c := mul_le_mul_of_nonneg_right realcap (sq_nonneg (X:ℝ))
    nlinarith only [p,c]
  have w := div_le_div_of_nonneg_right realcap realw.le
  have second := mul_le_mul (mul_le_mul_of_nonneg_left key (by norm_num : (0:ℝ)≤ 8))
    (show 1+(A:ℝ)/W≤1+90*((d:ℝ)+1)/W by linarith only [w]) (by positivity : 0≤ 1+(A:ℝ)/W) (by positivity)
  have eq : 8*(90*((d:ℝ)+1)/2^r)=720*(((d:ℝ)+1)/2^r) := by ring
  rw [eq] at second
  exact (local_fraction big wp).trans (add_le_add w second)

theorem moving_dyadic {X W r : ℕ → ℕ}
    (scale : ∀ᶠ d : ℕ in atTop, 2^d≤ X d)
    (time : ∀ᶠ d : ℕ in atTop, r d≤ 2*d)
    (pos : ∀ᶠ d : ℕ in atTop, 0< W d)
    (width : Tendsto (fun d : ℕ => ((d:ℝ)+1)/W d) atTop (𝓝 0))
    (sparse : Tendsto (fun d : ℕ => ((d:ℝ)+1)/(2:ℝ)^(r d)) atTop (𝓝 0)) :
    Tendsto (fun d => ((localRare (X d) (W d) (2*d-r d)).card:ℝ)/W d) atTop (𝓝 0) := by
  have z := (width.const_mul 90).add ((sparse.const_mul 720).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).add (width.const_mul 90)))
  simp only [mul_zero,add_zero,zero_mul,Pi.add_apply,Pi.mul_apply] at z
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ z
  filter_upwards [eventually_ge_atTop 16,scale,time,pos] with d hd hs ht hw
  simpa only [mul_div_assoc] using dyadic_fraction hd hs ht hw

theorem logarithmic_run_bound {d X W r : ℕ} (hd : 16≤ d) (scale : 2^d≤ X)
    (rr : r≤ 2*d) (reserve : 1440*(d+1)≤ 2^r)
    (full : ∀ n∈Finset.Ico X (X+W), 2*(n+1-(2*d-r))*Green51UnevenAddresses.value n 1≤ 2^n) :
    W≤ 270*(d+1) := by
  let T := 2*d-r
  have h := large_power hd
  have t : T≤ 2*d := Nat.sub_le _ _
  have a : 2*radius T+1≤ 90*(d+1) := by dsimp [radius];omega
  have big : 2*radius T≤ X := by omega
  have z : 2^T*2^r≤ X^2 := by
    rw [←pow_add,show T+r=2*d from Nat.sub_add_cancel rr,show 2*d=d+d by omega,pow_add,pow_two]
    exact Nat.mul_le_mul scale scale
  have cap : 16*(2*radius T+1)≤ 2^r := by omega
  have after := Nat.mul_le_mul_left (2^T) cap
  have saf : 16*(2*radius T+1)*2^T≤ X^2 := by nlinarith only [after,z]
  have w := full_run_bound big saf full
  omega

end Green51CorrectionDistribution

#print axioms Green51CorrectionDistribution.large_power
#print axioms Green51CorrectionDistribution.dyadic_fraction
#print axioms Green51CorrectionDistribution.moving_dyadic
#print axioms Green51CorrectionDistribution.logarithmic_run_bound
