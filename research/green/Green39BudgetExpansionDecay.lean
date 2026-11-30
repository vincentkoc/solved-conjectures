import Green39BudgetExpansionBarrier
import Green39ExpansionEntropyLoss
import Green39MaskCouponGeometry
import Green39MaskProbabilityDecay

/-! # A linear budget forces expansion past the ordinary covering width -/

open Real Finset Green39MaskSamplingInequality Green39IndependentSliceProbability
open Green39MaskParameterBounds Green39MaskCouponGeometry
open scoped Classical Pointwise

namespace Green39BudgetExpansionDecay

theorem finite {p k : ℕ} [Fact p.Prime] (B : ℕ) (hk : 6  ≤  k)
    (sq : k^2  ≤  p) (sq' : p < (k+1)^2)
    (warm : 8  ≤  a B*log k) (large : 8  ≤  a B*(k:ℝ))
    (thin : 4*log k  ≤  k) (ready : 2457600/(a B)^4  ≤  log k) :
    chance (Green39BudgetExpansionBarrier.wins (p:=p) k (width B k) (B*k)) k  ≤  exp (-log k) := by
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
  have lowH : 2  ≤  h := by
    have := mul_le_mul_of_nonneg_right (small B).1 hp.le
    change 8  ≤  a B*h at warm
    linarith
  have rr := rounding B k warm kp
  have rho : 0 < r := rr.2.1
  obtain ⟨sp,tp,slo,shi,mean⟩ := density (by omega : 3  ≤  k) sq sq'
  have norm : s+t=1 := by dsimp [t];ring
  have lengths := length (m:=m) (B:=B) kp hp.le warm large rr.1.2
  have ls : (l:ℝ)  ≤  2*(k:ℝ)*h := lengths.2
  have wide : (k:ℝ)*h  ≤  m := by
    have mh := rr.1.1
    change (1+a B/8)*(k:ℝ)*h  ≤  (m:ℝ) at mh
    have z : 0  ≤  a B*(k:ℝ)*h := by positivity
    linarith only [mh,z]
  have abundant := abundance (h:=h) (s:=s) kp hp.le sp.le slo wide rr.2.2.2
  have price := loss (l:=l) kp hp.le sp.le tp norm shi lengths.1
  have ml : m  ≤  l := by dsimp [l];omega
  have space : l  ≤  p := by
    have sqR : (k:ℝ)^2  ≤  p := by exact_mod_cast sq
    have hh := mul_le_mul_of_nonneg_right thin xx.le
    change 4*h*(k:ℝ)  ≤  (k:ℝ)*k at hh
    exact_mod_cast (show (l:ℝ)  ≤  p by nlinarith only [ls,sqR,hh,sq_nonneg (k:ℝ)])
  have fit : k  ≤  p := by nlinarith
  have low : η  ≤  exp ((r:ℝ)-(l:ℝ)*s/t) := by
    apply exp_le_exp.mpr
    have br : (3*a B/4)*h  ≤  (r:ℝ) := rr.2.2.1
    linarith only [br,price]
  have lp : 0 < l := by dsimp [l];omega
  have nw := windows kp lp hp sq thin ls
  have avg : exp (a B*h/4)=(k:ℝ)*η := by
    change _ = (k:ℝ)*exp (-((1-a B/4)*h))
    conv_rhs => lhs;rw [←exp_log xx]
    rw [←exp_add]
    congr 1
    dsimp [h]
    ring
  have rel : ((p/l:ℕ):ℝ)  ≤  (p:ℝ)/l := by
    apply (le_div_iff₀ (show (0:ℝ) < l by exact_mod_cast lp)).mpr
    exact_mod_cast Nat.div_mul_le_self p l
  have total := Green39ExpansionEntropyLoss.accumulate hp (exp_pos _).le nw avg
    (Green39ExpansionEntropyLoss.abundance ap hp.le ready)
  have gain : 100*h^2  ≤  (p:ℝ)/l*η := total.trans (mul_le_mul_of_nonneg_right rel (exp_pos _).le)
  let j := m/(k-1)
  have jp : j  ≤  p := (Nat.div_le_self ..).trans (ml.trans space)
  have jbound : (j:ℝ)  ≤  4*h := by
    have div : (j:ℝ)*((k-1:ℕ):ℝ)  ≤  m := by exact_mod_cast Nat.div_mul_le_self m (k-1)
    rw [Nat.cast_sub kp,Nat.cast_one] at div
    have ml' : (m:ℝ)  ≤  l := by exact_mod_cast ml
    have half : (k:ℝ)/2  ≤  (k:ℝ)-1 := by
      have two : (2:ℝ)  ≤  k := by exact_mod_cast (show 2  ≤  k by omega)
      linarith
    have left := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α:=ℝ) j)
    apply (mul_le_mul_iff_left₀ xx).mp
    linarith only [div,ml',left,ls]
  have marks : ((r*B:ℕ):ℝ)  ≤  h := by
    push_cast
    have l₁ := mul_le_mul_of_nonneg_right rr.2.2.2 (Nat.cast_nonneg (α:=ℝ) B)
    have l₂ := mul_le_mul_of_nonneg_right (small B).2 hp.le
    change (r:ℝ)*B  ≤  a B*h*B at l₁
    linarith only [l₁,l₂,hp.le]
  have mass := low.trans (Green39SparseWindowRate.witness l (l-2*r*B*(2*k)) r sp.le tp norm abundant)
  have cert := Green39BudgetExpansionBarrier.finite (p:=p) (B:=B) (by omega : 2  ≤  k)
    rho fit ml lp space sp tp norm mean mass
  refine cert.trans ?_
  rw [show -η*((p:ℝ)/l) = -((p:ℝ)/l*η) by ring]
  exact Green39ExpansionEntropyLoss.total hk sq' (Fact.out : p.Prime).one_le jp
    (exp_log xx) lowH jbound marks gain

#print axioms finite

end Green39BudgetExpansionDecay
