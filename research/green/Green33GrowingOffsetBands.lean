import Green33GrowingIntervals

/-! The constants in the complex quadratic template estimate are uniform in the offset band. -/
namespace Green33UniformSizeWindows
open Finset
open scoped Classical

def offsetBand (T U:ℂ) (H k:ℕ) : Prop :=
  ∃ e∈Icc (-(H:ℤ)) (H:ℤ), ∃ z:ℤ,(⌊center T U z⌋+e).toNat=k

private theorem band_count {T U:ℂ} {H b V:ℕ} {A:ℝ} (an:0≤A)
    (bound:∀ e∈Icc (-(H:ℤ)) (H:ℤ),
      (windowCount (fun k=>∃ z:ℤ,(⌊center T U z⌋+e).toNat=k) b V:ℝ) ≤ A) :
    (windowCount (offsetBand T U H) b V:ℝ)≤(2*((H:ℝ)+1))*A := by
  let I:=Icc (-(H:ℤ)) (H:ℤ)
  let P (e:ℤ) (k:ℕ):Prop:=∃ z:ℤ,(⌊center T U z⌋+e).toNat=k
  have sub: (windowCount (offsetBand T U H) b V:ℝ)≤∑ e∈I,(windowCount (P e) b V:ℝ) := by
    exact_mod_cast sum_window_bound I P b V
  have cnt:I.card≤2*(H+1):=by unfold I;rw [Int.card_Icc];omega
  calc
    _ ≤ _ := sub
    _ ≤ ∑ _e∈I,A := sum_le_sum bound
    _ = (I.card:ℝ)*A := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) an

private theorem band_outer {T U:ℂ} (H b V:ℕ) (vp:0<V) :
    (windowCount (offsetBand T U H) b V:ℝ)≤
      (16+32*‖T‖+2*U.im^2/‖T‖^2)*((H:ℝ)+1)*outerShape b V := by
  let D:ℝ:=16+32*‖T‖+2*U.im^2/‖T‖^2
  have dn:0≤D:=by dsimp [D];positivity
  have hn:0≤(H:ℝ)+1:=by positivity
  have os:=one_le_outer b V
  have on:0≤outerShape b V:=(by norm_num : (0:ℝ)≤1).trans os
  have quot:0≤2*U.im^2/‖T‖^2:=by positivity
  have co:2*(7+16*‖T‖)≤D:=by dsimp [D];linarith only [quot]
  change _≤D*((H:ℝ)+1)*outerShape b V
  have close:(∀ e∈Icc (-(H:ℤ)) (H:ℤ),
      (windowCount (fun k=>∃ z:ℤ,(⌊center T U z⌋+e).toNat=k) b V:ℝ) ≤
          (7+16*‖T‖)*outerShape b V) →
      (windowCount (offsetBand T U H) b V:ℝ)≤D*((H:ℝ)+1)*outerShape b V := by
    intro fit
    have cap:=band_count (T:=T) (U:=U) (mul_nonneg (by positivity) on) fit
    exact cap.trans (by calc
      _ = (2*(7+16*‖T‖))*((H:ℝ)+1)*outerShape b V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right co hn) on)
  by_cases nz:T=0
  · apply close;intro e _
    have cap:windowCount (fun k=>∃ z:ℤ,(⌊center T U z⌋+e).toNat=k) b V≤1+2*(2*0+1):=
      template_count_of_width T U e b V 0 (fun h=>(h nz).elim)
    have three:(windowCount (fun k=>∃ z:ℤ,(⌊center T U z⌋+e).toNat=k) b V:ℝ)≤3:=by exact_mod_cast cap
    simpa [nz] using three.trans (by linarith only [os] : (3:ℝ)≤7*outerShape b V)
  have tn:0<‖T‖^2:=sq_pos_of_pos (norm_pos_iff.mpr nz)
  by_cases far:2*(‖T‖^2*((H:ℝ)+1)+U.im^2)≤‖T‖^2*((b:ℝ)+1)
  · apply close;intro e he
    obtain ⟨lo,hi⟩:=mem_Icc.mp he
    have er:|(e:ℝ)|≤H:=abs_le.mpr ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩
    exact template_outer_count nz e b V vp (by nlinarith only [far,mul_le_mul_of_nonneg_left er tn.le])
  have hdiv:((b:ℝ)+1)-2*((H:ℝ)+1)≤2*U.im^2/‖T‖^2:=by
    apply (le_div_iff₀ tn).mpr
    nlinarith only [lt_of_not_ge far]
  have base:Real.sqrt ((b:ℝ)+1)≤(b:ℝ)+1 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg (b:ℝ),Nat.cast_nonneg (α:=ℝ) b]
  have root:Real.sqrt ((b:ℝ)+1)≤D*((H:ℝ)+1):=by
    dsimp [D]
    nlinarith only [base,hdiv,quot,Nat.cast_nonneg (α:=ℝ) H,
      mul_nonneg quot (Nat.cast_nonneg (α:=ℝ) H),mul_nonneg (norm_nonneg T) hn]
  have rp:0<Real.sqrt ((b:ℝ)+1):=Real.sqrt_pos.mpr (by positivity)
  have rr:=mul_le_mul_of_nonneg_right root (div_nonneg (Nat.cast_nonneg (α:=ℝ) V) rp.le)
  rw [show Real.sqrt ((b:ℝ)+1)*(V/Real.sqrt ((b:ℝ)+1))=(V:ℝ) by field_simp] at rr
  have cap:windowCount (offsetBand T U H) b V≤V:=(card_filter_le ..).trans_eq (card_range _)
  have vr:(windowCount (offsetBand T U H) b V:ℝ)≤V:=by exact_mod_cast cap
  unfold outerShape
  nlinarith only [vr,rr,mul_nonneg dn hn]

theorem growing_band (T U:ℂ):GrowingWindows (offsetBand T U) := by
  let D:ℝ:=16+32*‖T‖+2*U.im^2/‖T‖^2
  have dn:0≤D:=by dsimp [D];positivity
  refine ⟨D,dn,fun H b V vp=>?_⟩
  unfold intervalScale
  rw [mul_min_of_nonneg _ _ (mul_nonneg dn (by positivity))]
  apply le_min _ (band_outer H b V vp)
  have cap:=band_count (T:=T) (U:=U) (H:=H) (b:=b) (V:=V)
    (A:=(7+8*‖T‖)*Real.sqrt V) (by positivity) (fun e _=>template_sqrt_count T U e b V vp)
  have co:2*(7+8*‖T‖)≤D:=by dsimp [D];linarith only [norm_nonneg T,show 0≤2*U.im^2/‖T‖^2 by positivity]
  exact cap.trans (by calc
    _ = (2*(7+8*‖T‖))*((H:ℝ)+1)*Real.sqrt V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right co (by positivity)) (Real.sqrt_nonneg _))

#print axioms growing_band
end Green33UniformSizeWindows
