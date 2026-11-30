import Green39CouponWindowScale
import Green39RareCellLimit

/-! # The Bernoulli window at an almost critical group order -/

open Real Filter Topology Green39CouponWindowScale Green39RareCellLimit

namespace Green39ShiftedCouponRates

noncomputable def occupancy (N m : ℕ → ℕ) (k : ℕ) : ℝ := (k:ℝ)*m k/N k
noncomputable def multiplier (s : ℝ) (k : ℕ) : ℝ := 1+s/(log k)^2
noncomputable def inclusion (s : ℝ) (N : ℕ → ℕ) (k : ℕ) : ℝ := (k:ℝ)*multiplier s k/N k

structure Window (c : ℝ) (N m : ℕ → ℕ) : Prop where
  room : ∀ᶠ k in atTop, 0 < m k ∧ k^2≤N k
  centered : Tendsto (fun k => occupancy N m k-level c k) atTop (𝓝 0)

theorem multiplier_limit (s : ℝ) : Tendsto (multiplier s) atTop (𝓝 1) := by
  change Tendsto (fun k : ℕ => 1+s/(log k)^2) atTop (𝓝 1)
  simpa only [Function.comp_apply,add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add
    (tendsto_const_nhds.div_atTop (a:=s) ((tendsto_pow_atTop (by norm_num : 2≠0)).comp log_top))

structure Legal (s : ℝ) (N m : ℕ → ℕ) (k : ℕ) : Prop where
  kp : 0<k
  mp : 0 < m k
  positive : 0<(N k:ℝ)
  pos : 0 < inclusion s N k
  small : inclusion s N k≤1/2
  rate : inclusion s N k≤2/k
  factor : multiplier s k≤2
  dist : 0<shift k
  mean : (N k:ℝ)*inclusion s N k=(k:ℝ)+s*shift k

theorem legal {N m : ℕ → ℕ} {c : ℝ} (W : Window c N m) (s : ℝ) :
    ∀ᶠ k in atTop, Legal s N m k := by
  have mul := multiplier_limit s
  filter_upwards [W.room,mul.eventually (lt_mem_nhds zero_lt_one),mul.eventually_le_const (by norm_num : (1:ℝ)<2),
    eventually_ge_atTop (4:ℕ),log_top.eventually_gt_atTop (0:ℝ)] with k ⟨mp,big⟩ pos hi four logpos
  have kr : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have sq : (k:ℝ)^2≤N k := by exact_mod_cast big
  have nr := (sq_pos_of_pos kr).trans_le sq
  have ppos : 0 < inclusion s N k := div_pos (mul_pos kr pos) nr
  have cap : inclusion s N k≤2/k := (div_le_div_iff₀ nr kr).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg (k:ℝ)),sq])
  have e : (4:ℝ)≤k := by exact_mod_cast four
  have half := (div_le_iff₀ kr).mpr (show (2:ℝ)≤(1/2)*(k:ℝ) by linarith only [e])
  refine ⟨by omega,mp,nr,ppos,cap.trans half,cap,hi,div_pos kr (sq_pos_of_pos logpos),?_⟩
  dsimp [inclusion,multiplier,shift]
  field_simp

theorem variance_limit {N m : ℕ → ℕ} {c : ℝ} (W : Window c N m) (s : ℝ) :
    Tendsto (fun k => (N k:ℝ)*inclusion s N k*(1-inclusion s N k)/(shift k)^2) atTop (𝓝 0) := by
  have top := (log_loss 4).const_mul 2
  simp only [mul_zero] at top
  apply squeeze_zero' _ _ top
  · filter_upwards [legal W s] with k h
    exact div_nonneg (mul_nonneg (mul_nonneg h.positive.le h.pos.le) (by linarith only [h.small])) (sq_nonneg _)
  · filter_upwards [legal W s,log_top.eventually_gt_atTop (0:ℝ)] with k h z
    have kr : 0<(k:ℝ) := by exact_mod_cast h.kp
    have mean : (N k:ℝ)*inclusion s N k=(k:ℝ)*multiplier s k := by dsimp [inclusion];field_simp [h.positive.ne']
    have upper := mul_le_mul (mul_le_mul_of_nonneg_left h.factor kr.le)
      (show 1-inclusion s N k≤1 by linarith only [h.pos]) (show 0≤1-inclusion s N k by linarith only [h.small]) (show 0≤(k:ℝ)*2 by positivity)
    rw [mean]
    calc
      _ ≤ ((k:ℝ)*2*1)/(shift k)^2 := div_le_div_of_nonneg_right upper (sq_nonneg _)
      _ = _ := by dsimp [shift];field_simp

theorem empty_rate {N m : ℕ → ℕ} {c : ℝ} (W : Window c N m) (s : ℝ) :
    Tendsto (fun k => ((N k:ℝ)/m k)*(1-inclusion s N k)^(m k)) atTop (𝓝 (exp (-c))) := by
  let a := occupancy N m
  have cmp := gap W.centered
  have til := (small_shift W.centered).const_mul s
  have mean := cmp.add til
  simp only [mul_zero,add_zero] at mean
  have id (k : ℕ) : (m k:ℝ)*inclusion s N k=a k*multiplier s k := by dsimp [a,occupancy,inclusion];ring
  apply misses
  · filter_upwards [legal W s] with k h
    exact ⟨div_pos h.positive (by exact_mod_cast h.mp),h.pos.le,h.small⟩
  · apply mean.congr'
    filter_upwards [legal W s] with k h
    have kr : (k:ℝ)≠0 := by exact_mod_cast h.kp.ne'
    have mr : (m k:ℝ)≠0 := by exact_mod_cast h.mp.ne'
    have cancel : (k:ℝ)/a k=(N k:ℝ)/m k := by dsimp [a,occupancy];field_simp [h.positive.ne']
    change a k-log (k/a k)+s*(a k/(log k)^2)=(m k:ℝ)*inclusion s N k-log ((N k:ℝ)/m k)
    rw [cancel,id];dsimp [multiplier];ring
  · have loss := (linear_loss W.centered).const_mul 4
    simp only [mul_zero] at loss
    apply squeeze_zero' (Eventually.of_forall fun k => mul_nonneg (by positivity) (sq_nonneg _)) _ loss
    filter_upwards [legal W s] with k h
    have nonneg : 0≤a k := by dsimp [a,occupancy];positivity
    calc
      (m k:ℝ)*(inclusion s N k)^2 = (a k*multiplier s k)*inclusion s N k := by rw [←id];ring
      _ ≤ (a k*2)*(2/k) := mul_le_mul (mul_le_mul_of_nonneg_left h.factor nonneg) h.rate h.pos.le (by positivity)
      _ = _ := by ring

theorem cell_vanishes {N m : ℕ → ℕ} {c : ℝ} (W : Window c N m) (s : ℝ) :
    Tendsto (fun k => (1-inclusion s N k)^(m k)) atTop (𝓝 0) := by
  have h := (empty_rate W s).mul (linear_loss W.centered)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [legal W s] with k g
  have kr : (k:ℝ)≠0 := by exact_mod_cast g.kp.ne'
  have mr : (m k:ℝ)≠0 := by exact_mod_cast g.mp.ne'
  dsimp [occupancy]
  field_simp [g.positive.ne']

#print axioms variance_limit
#print axioms empty_rate
#print axioms cell_vanishes

end Green39ShiftedCouponRates
