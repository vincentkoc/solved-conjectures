import Green39CouponWindowOrders
import Green39SecondOrderTemplates

/-! # Uniform upper and cyclic lower probabilities at the second-order scale -/

open Real Finset Filter Topology Green39CouponWindowOrders Green39CouponWindowScale Green39ShiftedCouponRates
open Green39SecondOrderTemplates Green39IndependentSliceProbability Green39RareCellLimit
open scoped Pointwise Classical

namespace Green39CouponWindow

noncomputable def profile (c : ℝ) : ℝ := exp (-exp (-c))

noncomputable def upperBound (c : ℝ) (k : ℕ) : ℝ :=
  let p := inclusion 1 (fun j => j^2) k
  exp (-(((k^2:ℕ):ℝ)/budget c k*(1-p)^(budget c k)))+
    2*((k^2:ℕ)*p*(1-p)/(shift k)^2)

noncomputable def lowerBound (c : ℝ) (k : ℕ) : ℝ :=
  let p := inclusion (-1) (order c) k
  (1-(1-p)^(cell c k))^(index c k)-(order c k:ℝ)*p*(1-p)/(shift k)^2

theorem upper_limit (c : ℝ) : Tendsto (upperBound c) atTop (𝓝 (profile c)) := by
  have rate := empty_rate (upper_window c) 1
  have top := (Real.continuous_exp.tendsto _).comp rate.neg
  have error := (variance_limit (upper_window c) 1).const_mul 2
  unfold upperBound
  simpa only [profile,mul_zero,add_zero,Function.comp_apply] using top.add error

theorem lower_limit (c : ℝ) : Tendsto (lowerBound c) atTop (𝓝 (profile c)) := by
  let p := inclusion (-1) (order c)
  let z := fun k => (1-p k)^(cell c k)
  have W := lower_window c
  have rate := empty_rate W (-1)
  have law : Tendsto (fun k => (index c k:ℝ)*z k) atTop (𝓝 (exp (-c))) := by
    apply rate.congr'
    filter_upwards [cyclic_data c] with k ⟨_,mp,_,_,_⟩
    have mr : (cell c k:ℝ)≠0 := by exact_mod_cast mp.ne'
    dsimp [z,p,order];push_cast;field_simp
  have pos : ∀ᶠ k in atTop, 0≤z k := (legal W (-1)).mono fun k h =>
    pow_nonneg (by change 0≤1-inclusion (-1) (order c) k;linarith only [h.small]) _
  have lower := all_hit pos (cell_vanishes W (-1)) law
  unfold lowerBound
  simpa only [profile,z,p,sub_zero] using lower.sub (variance_limit W (-1))

theorem upper (c : ℝ) : ∀ᶠ k : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G],
    k^2≤Fintype.card G → ∀ T : Finset G, T.card≤budget c k →
      chance (fun A => A+T=univ) k ≤ upperBound c k := by
  filter_upwards [budget_range c,legal (upper_window c) 1] with k ⟨kp,small,big⟩ h
  intro G _ _ order T cap
  let n := Fintype.card G
  let n₀ := k^2
  let M := budget c k
  let D := shift k
  let p₀ := inclusion 1 (fun j => j^2) k
  let p := (n₀:ℝ)*p₀/n
  have nn : 0<(n:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=G))
  have lo : (n₀:ℝ)≤n := by exact_mod_cast order
  have pos : 0<p := div_pos (mul_pos h.positive h.pos) nn
  have le : p≤p₀ := (div_le_iff₀ nn).mpr (by nlinarith only [mul_le_mul_of_nonneg_right lo h.pos.le])
  have half : p₀≤1/2 := h.small
  have mean : (n:ℝ)*p=n₀*p₀ := by dsimp [p];field_simp
  have kfit : k≤Fintype.card G := small.trans (big.trans order)
  have mp : 0 < M := kp.trans_le small
  have real_m : 0<(M:ℝ) := by exact_mod_cast mp
  have shift_ok : (k:ℝ)+D≤(n:ℝ)*p := by rw [mean];simpa only [one_mul] using h.mean.ge
  have first := upper_estimate (m:=M) T kfit mp (big.trans order) cap pos (by linarith only [le,half] : 0<1-p)
    (by ring) h.dist shift_ok
  apply first.trans
  apply add_le_add
  · apply exp_le_exp.mpr (neg_le_neg _)
    exact mul_le_mul (div_le_div_of_nonneg_right lo real_m.le)
      (pow_le_pow_left₀ (by linarith only [half] : 0≤1-p₀) (by linarith only [le]) M)
      (pow_nonneg (by linarith only [half]) M) (by positivity)
  · change (n:ℝ)*p*(1-p)/D^2≤2*((n₀:ℝ)*p₀*(1-p₀)/D^2)
    rw [mean,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg D)
    have nonneg : 0≤(n₀:ℝ)*p₀ := mul_nonneg h.positive.le h.pos.le
    nlinarith only [mul_le_mul_of_nonneg_left (show 1-p≤2*(1-p₀) by linarith only [half,pos]) nonneg]

theorem lower (c : ℝ) : ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, ∃ hN : 0<N, letI : NeZero N := ⟨hN.ne'⟩
    N.sqrt=k ∧ ∃ T : Finset (ZMod N), T.card≤budget c k ∧
      lowerBound c k ≤ chance (fun A => A+T=univ) k := by
  filter_upwards [cyclic_data c,legal (lower_window c) (-1),budget_range c] with k data g fit
  let b := index c k
  let m := cell c k
  have bn : 0<b := data.1
  have mn : 0 < m := data.2.1
  have order_pos := Nat.mul_pos bn mn
  let : NeZero b := ⟨bn.ne'⟩
  let : NeZero (b*m) := ⟨order_pos.ne'⟩
  obtain ⟨T,size,hit⟩ := subgroup_estimate (m:=m) bn
  let p := inclusion (-1) (order c) k
  have shift_ok : (b*m:ℕ)*p+shift k≤k := by
    have mean := g.mean
    change (order c k:ℝ)*p+shift k≤k
    linarith only [mean]
  have kfit : k≤b*m := fit.2.1.trans (fit.2.2.trans data.2.2.2.1)
  have bound := hit k kfit p (1-p) (shift k) g.pos.le (by linarith only [g.small]) (by ring) g.dist shift_ok
  exact ⟨b*m,order_pos,data.2.2.2.2,T,size.le.trans data.2.2.1,bound⟩

#print axioms upper_limit
#print axioms lower_limit
#print axioms upper
#print axioms lower

end Green39CouponWindow
