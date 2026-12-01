import Green84WindowOrthogonality

/-! A time-domain correlation test for an arbitrary finite menu of odd lags. -/

open Finset MeasureTheory Complex Green84UnitCharacters Green84SignedLagSections
open Green84PairedSpectrum Green84OddLagEnvelope Green84ParityCovariance Green84WindowOrthogonality

namespace Green84FiniteParityLagBound

noncomputable def test (s D : Finset ℕ) (a b : ℕ → ℝ) (p : ℕ) : ℝ :=
  2*∑ d ∈ D,b d*sectionLag s a d p

theorem identity (s D : Finset ℕ) (a b : ℕ → ℝ) (p : ℕ) (hp : p<2) (odd : ∀ d∈D,Odd d) :
    test s D a b p=mean (fun x => cosine D b x*power s a x+
      (-1:ℝ)^p*sine D b x*(cross s a (twist a) x).im) := by
  let F (d : ℕ) (x : ℝ) := (wave d x).re*power s a x+
    (-1:ℝ)^p*((wave d x).im*(cross s a (twist a) x).im)
  have cr (d : ℕ) : Continuous (fun x => (wave d x).re*power s a x) :=
    (Complex.continuous_re.comp (wave_cont _)).mul (power_cont _ _)
  have ci (d : ℕ) : Continuous (fun x => (wave d x).im*(cross s a (twist a) x).im) :=
    (Complex.continuous_im.comp (wave_cont _)).mul (Complex.continuous_im.comp (cross_cont _ _ _))
  have hF (d : ℕ) (hd : d∈D) : mean (F d)=2*sectionLag s a d p := by
    have ct : Continuous (fun x => (-1:ℝ)^p*((wave d x).im*(cross s a (twist a) x).im)) := continuous_const.mul (ci d)
    dsimp only [F]
    rw [mean_add _ _ (cr d) ct,mean_mul,ordinary,twisted _ _ _ (odd d hd),
      split _ _ _ _ hp]
  have point (x : ℝ) : cosine D b x*power s a x+(-1:ℝ)^p*sine D b x*(cross s a (twist a) x).im=
      ∑ d ∈ D,b d*F d x := by
    rw [cosine_sum,sine_sum,sum_mul,mul_sum,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    dsimp [F]
    ring
  rw [funext point]
  unfold mean test
  have ct (d : ℕ) : Continuous (fun x => b d*F d x) := continuous_const.mul ((cr d).add (continuous_const.mul (ci d)))
  rw [intervalIntegral.integral_finsetSum (fun d _ => (ct d).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul,mul_sum]
  apply sum_congr rfl
  intro d hd
  change 2*(b d*sectionLag s a d p)=b d*mean (F d)
  rw [hF d hd]
  ring

theorem absolute_shift (s D : Finset ℕ) (a b : ℕ → ℝ) (odd : ∀ d∈D,Odd d) :
    mean (fun x => |sine D b x| *power s a (x+1/2))=mean (fun x => |sine D b x| *power s a x) := by
  have per : Function.Periodic (fun x => |sine D b x| *power s a x) 1 := by
    intro x
    simp only [sine,power,periodic D b x,periodic s a x]
  have h := shift _ per (1/2)
  simpa only [sin_half D b odd,abs_neg] using h

theorem signed (s D : Finset ℕ) (a b : ℕ → ℝ) (p : ℕ) (hp : p<2) (odd : ∀ d∈D,Odd d)
    (ε : ℝ) (he : ε^2=1) : ε*test s D a b p ≤ mean (fun x => kernel D b ε x*power s a x) := by
  let q := (-1:ℝ)^p
  let C := cosine D b
  let S := sine D b
  let X (x : ℝ) := (cross s a (twist a) x).im
  let V := power s a
  let Vh (x : ℝ) := V (x+1/2)
  have cC : Continuous C := cos_cont _ _
  have cS : Continuous S := sin_cont _ _
  have cX : Continuous X := Complex.continuous_im.comp (cross_cont _ _ _)
  have cV : Continuous V := power_cont _ _
  have cH : Continuous Vh := cV.comp (continuous_id.add continuous_const)
  have ae : |ε|=1 := by nlinarith [sq_abs ε,abs_nonneg ε]
  have aq : |q|=1 := by simp [q,abs_pow]
  have h (x : ℝ) : ε*(C x*V x+q*S x*X x)≤
      (ε*C x*V x+|S x| *V x/2)+|S x| *Vh x/2 := by
    have h1 := le_abs_self (ε*(q*S x*X x))
    simp only [abs_mul,ae,aq,one_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (cross_bound s a x) (abs_nonneg (S x))
    change |S x| *|X x| ≤ |S x| *((V x+Vh x)/2) at h2
    linarith only [h1,h2]
  rw [identity _ _ _ _ _ hp odd,← mean_mul]
  have hm := mean_mono (f:=fun x => ε*(C x*V x+q*S x*X x)) (g:=fun x =>
    (ε*C x*V x+|S x| *V x/2)+|S x| *Vh x/2) (by fun_prop) (by fun_prop) h
  have hs : mean (fun x => |S x| *Vh x)=mean (fun x => |S x| *V x) := absolute_shift _ _ _ _ odd
  have a1 : Continuous (fun x => ε*C x*V x) := (continuous_const.mul cC).mul cV
  have a2 : Continuous (fun x => |S x| *V x) := cS.abs.mul cV
  have a3 : Continuous (fun x => |S x| *Vh x) := cS.abs.mul cH
  have divhalf (F : ℝ → ℝ) : mean (fun x => F x/2)=mean F/2 := by
    change (∫ x in (0:ℝ)..1,F x/2)=_
    exact intervalIntegral.integral_div 2 F
  have c12 : Continuous (fun x => ε*C x*V x+|S x| *V x/2) := a1.add (a2.div_const 2)
  rw [mean_add _ _ c12 (a3.div_const 2), mean_add _ _ a1 (a2.div_const 2),
    divhalf,divhalf,hs] at hm
  change mean (fun x => ε*(C x*V x+q*S x*X x)) ≤ mean (fun x => (ε*C x+|S x|)*V x)
  simp only [add_mul]
  rw [mean_add _ _ a1 a2]
  linarith only [hm]

theorem bound (s D : Finset ℕ) (a b : ℕ → ℝ) (p : ℕ) (hp : p<2) (odd : ∀ d∈D,Odd d) :
    let L := mean (fun x => |sine D b x|)
    let E := mean (power s a)
    |test s D a b p| ≤ L*E+Real.sqrt (((∑ d ∈ D,(b d)^2)-L^2)*(mean (fun x => (power s a x)^2)-E^2)) := by
  dsimp only
  have h (ε : ℝ) (he : ε^2=1) : ε*test s D a b p ≤
      mean (fun x => |sine D b x|)*mean (power s a)+Real.sqrt
        (((∑ d ∈ D,(b d)^2)-(mean (fun x => |sine D b x|))^2)*
          (mean (fun x => (power s a x)^2)-(mean (power s a))^2)) := by
    have t := (signed s D a b p hp odd ε he).trans (estimate _ _ (power_cont _ _) (kernel_cont D b ε))
    simpa only [kernel_energy D b odd ε he,kernel_mean D b odd ε] using t
  rcases le_total 0 (test s D a b p) with u|u
  · simpa [abs_of_nonneg u] using h 1 (by norm_num)
  · simpa [abs_of_nonpos u] using h (-1) (by norm_num)

end Green84FiniteParityLagBound
