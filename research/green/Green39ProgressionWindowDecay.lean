import Green39SparseWindowRate
import Green39MaskCouponGeometry
import Green39MaskProbabilityDecay

/-! # Finite all-direction bound beyond the ordinary critical width -/

open Real Finset Green39MaskSamplingInequality Green39IndependentSliceProbability
open Green39MaskParameterBounds Green39MaskCouponGeometry
open scoped Classical Pointwise

namespace Green39ProgressionWindowDecay

theorem finite {p k : ℕ} [Fact p.Prime] (B : ℕ) (hk : 6 ≤ k)
    (sq : k^2 ≤ p) (sq' : p < (k+1)^2)
    (warm : 8 ≤ a B*log k) (large : 8 ≤ a B*(k:ℝ))
    (thin : 4*log k ≤ k) (ready : 15360/(a B)^3 ≤ log k) :
    chance (anyArc (p:=p) (width B k) (B*k)) k ≤ exp (-log k) := by
  let m := width B k
  let r := crowd B k
  let l := m+k-1
  let h := log (k:ℝ)
  let s := (k:ℝ)/p
  let t := 1-s
  let η := exp (-((1-a B/4)*h))
  have ap := positive B
  have kp : 0 < k := by omega
  have xx : 0 < (k:ℝ) := by exact_mod_cast kp
  have hp : 0 < h := log_pos (show (1:ℝ) < k by exact_mod_cast (show 1<k by omega))
  have lowH : 2 ≤ h := by
    have := mul_le_mul_of_nonneg_right (small B).1 hp.le
    change 8 ≤ a B*h at warm
    linarith
  have rr := rounding B k warm kp
  have rho : 0 < r := rr.2.1
  obtain ⟨sp,tp,slo,shi,mean⟩ := density (by omega : 3 ≤ k) sq sq'
  have norm : s+t=1 := by dsimp [t];ring
  have lengths := length (m:=m) (B:=B) kp hp.le warm large rr.1.2
  have ls : (l:ℝ) ≤ 2*(k:ℝ)*h := lengths.2
  have wide : (k:ℝ)*h ≤ m := by
    have mh := rr.1.1
    change (1+a B/8)*(k:ℝ)*h ≤ (m:ℝ) at mh
    have z : 0 ≤ a B*(k:ℝ)*h := by positivity
    linarith only [mh,z]
  have abundant := abundance (h:=h) (s:=s) kp hp.le sp.le slo wide rr.2.2.2
  have price := loss (l:=l) kp hp.le sp.le tp norm shi lengths.1
  have short : m ≤ p := by
    have ml : m ≤ l := by dsimp [l];omega
    have mp : (m:ℝ) ≤ p := by
      have sqR : (k:ℝ)^2 ≤ p := by exact_mod_cast sq
      have hh := mul_le_mul_of_nonneg_right thin xx.le
      have ml' : (m:ℝ) ≤ l := by exact_mod_cast ml
      change 4*h*(k:ℝ) ≤ (k:ℝ)*k at hh
      nlinarith only [ls,ml',sqR,hh,sq_nonneg (k:ℝ)]
    exact_mod_cast mp
  have fit : k ≤ p := by nlinarith
  have ep : η ≤ 1 := exp_le_one_iff.mpr (by
    have := (small B).1
    exact neg_nonpos.mpr (mul_nonneg (by linarith) hp.le))
  have low : η ≤ exp ((r:ℝ)-(l:ℝ)*s/t) := by
    apply exp_le_exp.mpr
    have br : (3*a B/4)*h ≤ (r:ℝ) := rr.2.2.1
    linarith only [br,price]
  have cert := Green39SparseWindowRate.cyclic (p:=p) (k:=k) (B:=B) short kp rho sp tp norm mean fit ep abundant low
  have lp : 0 < l := by dsimp [l];omega
  have nw := windows kp lp hp sq thin ls
  have avg : exp (a B*h/4)=(k:ℝ)*η := by
    change _ = (k:ℝ)*exp (-((1-a B/4)*h))
    conv_rhs => lhs;rw [←exp_log xx]
    rw [←exp_add]
    congr 1
    dsimp [h]
    ring
  have many := Green39MaskProbabilityDecay.accumulation hp (exp_pos _).le nw avg
    (Green39MaskProbabilityDecay.gain ap hp.le ready)
  have size : ((m/k+2:ℕ):ℝ) ≤ 3*h := by
    have div : ((m/k:ℕ):ℝ)*k ≤ m := by exact_mod_cast Nat.div_mul_le_self m k
    have ml : (m:ℝ) ≤ l := by exact_mod_cast (show m ≤ l by dsimp [l];omega)
    have q := (mul_le_mul_iff_left₀ xx).mp (show ((m/k:ℕ):ℝ)*k ≤ (2*h)*k by linarith only [div,ml,ls])
    push_cast
    linarith only [q,lowH]
  refine cert.trans ?_
  change (p:ℝ)*2^(m/k+2)*((p:ℝ)+1)*exp (-((p/l:ℕ):ℝ)*η) ≤ exp (-h)
  rw [neg_mul]
  exact Green39MaskProbabilityDecay.decay p k (m/k+2) (x:=((p/l:ℕ):ℝ)*η) hk sq' (exp_log xx) hp.le size many

#print axioms finite

end Green39ProgressionWindowDecay
