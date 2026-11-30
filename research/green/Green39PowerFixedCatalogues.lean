import Green39SparsePowerPenalty
import Green39CatalogueTails

/-! # How many prescribed constant-budget templates a power-slice cover needs -/

open Real Filter Topology Finset Green39PowerSliceSizes Green39SparsePowerPenalty Green39NewmanSliceTail
open Green39TripleEntropy Green39CatalogueTails Green39IndependentSliceProbability
open scoped Pointwise Classical

namespace Green39PowerFixedCatalogues

theorem catalogue {θ C b : ℝ} (tp : 0<θ) (to' : θ<1) (cp : 0<C) (cb : C<b) :
    ∀ᶠ N : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G], Fintype.card G=N →
      ∀ I : Finset (Finset G), (∀ T∈I, T.card ≤ ⌊C*(N:ℝ)^(1-θ)⌋₊) →
        chance (fun A => ∃ T∈I, A+T=univ) (count θ N) ≤
          I.card*(((N:ℝ)+1)*exp (-(exp (-b)/C)*(N:ℝ)^θ)) := by
  have xgrow := (tendsto_rpow_atTop tp).comp tendsto_natCast_atTop_atTop
  have ygrow := (tendsto_rpow_atTop (sub_pos.mpr to')).comp tendsto_natCast_atTop_atTop
  filter_upwards [xgrow.eventually_ge_atTop C,ygrow.eventually_ge_atTop (1/C),ygrow.eventually_ge_atTop (2:ℝ),
    ygrow.eventually_ge_atTop (b/(b-C)),(grows tp).eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with N cx yc two slack kp np
  intro G _ _ eq I card
  let x := (N:ℝ)^θ
  let y := (N:ℝ)^(1-θ)
  let m := ⌊C*y⌋₊
  let k := count θ N
  have nn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have xp : 0<x := rpow_pos_of_pos nn _
  have yp : 0<y := rpow_pos_of_pos nn _
  have xy := product nn θ
  change x*y=(N:ℝ) at xy
  have ax : (k:ℝ)≤x := Nat.floor_le xp.le
  have floor : (m:ℝ)≤C*y := Nat.floor_le (mul_pos cp yp).le
  have fit : m≤N := by
    have c : C≤x := cx
    exact_mod_cast floor.trans ((mul_le_mul_of_nonneg_right c yp.le).trans_eq xy)
  have ks : k<N := by
    have y2 : (2:ℝ)≤y := two
    exact_mod_cast (show (k:ℝ)<N by nlinarith only [ax,xy,xp,mul_le_mul_of_nonneg_left y2 xp.le])
  have mp : 0 < m := Nat.floor_pos.mpr (by have lo : 1/C ≤ y := yc;have e := (div_le_iff₀ cp).mp lo;linarith only [e,mul_comm y C])
  have cut : b≤(b-C)*y := by
    have lo : b/(b-C)≤y := slack
    rw [mul_comm];exact (div_le_iff₀ (sub_pos.mpr cb)).mp lo
  have pen := mass_bound nn xp (by exact_mod_cast mp) cp cb ax xy floor cut
  have fixed (T : Finset G) (ht : T∈I) : chance (fun A => A+T=univ) k ≤ ((N:ℝ)+1)*exp (-(exp (-b)/C)*x) := by
    have tail := Green39NewmanSliceTail.tail T kp (show k<Fintype.card G by rw [eq];exact ks) mp (show m≤Fintype.card G by rw [eq];exact fit) (card T ht)
    rw [eq] at tail
    apply tail.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    linarith only [pen,mul_div_assoc x (exp (-b)) C,mul_comm x (exp (-b)/C)]
  apply (chance_catalogue I _ k).trans
  calc
    _ ≤ ∑ _T∈I, ((N:ℝ)+1)*exp (-(exp (-b)/C)*x) := sum_le_sum fixed
    _ = _ := by simp [x]

/-- Exponentially many prescribed witnesses can still have exponentially small success. -/
theorem advice {θ C s r : ℝ} (tp : 0 < θ) (to' : θ < 1) (cp : 0 < C)
    (sp : 0 ≤ s) (rp : 0 < r) (slack : s+r < exp (-C)/C) :
    ∀ᶠ N : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G], Fintype.card G=N →
      ∀ I : Finset (Finset G), (I.card:ℝ) ≤ exp (s*(N:ℝ)^θ) →
        (∀ T∈I, T.card ≤ ⌊C*(N:ℝ)^(1-θ)⌋₊) →
        chance (fun A => ∃ T∈I, A+T=univ) (count θ N)  ≤  exp (-r*(N:ℝ)^θ) := by
  let D := (s+r+exp (-C)/C)/2
  have lo : s+r < D := by dsimp [D];linarith only [slack]
  have hi : D < exp (-C)/C := by dsimp [D];linarith only [slack]
  have pos : 0 < C*D := mul_pos cp (by linarith only [lo,sp,rp])
  let b := -log (C*D)
  have cb : C < b := by
    have e : exp (log (C*D))  <  exp (-C) := by
      rw [exp_log pos,mul_comm];exact (lt_div_iff₀ cp).mp hi
    have := exp_lt_exp.mp e
    dsimp [b];linarith
  have mass : exp (-b)/C=D := by dsimp [b];rw [neg_neg,exp_log pos];field_simp
  have gap : 0 < D-s-r := by linarith only [lo]
  have top : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [catalogue tp to' cp cb,top.eventually
    (polynomial_domination (C:=2/(D-s-r)) tp (by positivity) 1),eventually_ge_atTop (2:ℕ)] with N cat saved two
  intro G _ _ eq I size cap
  have nn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let x := (N:ℝ)^θ
  have save : 2*log N ≤ (D-s-r)*x := by
    rw [pow_one,mul_comm θ,←rpow_def_of_pos nn] at saved
    have aux := mul_le_mul_of_nonneg_left saved gap.le
    field_simp [ne_of_gt gap] at aux
    change 2*log (N:ℝ) ≤ (D-s-r)*(N:ℝ)^θ
    linarith
  have pref : (N:ℝ)+1 ≤ exp (2*log N) := by
    rw [two_mul,exp_add,exp_log nn]
    have n : (2:ℝ) ≤ N := by exact_mod_cast two
    nlinarith only [n,mul_nonneg (sub_nonneg.mpr n) nn.le]
  have total := cat G eq I cap
  rw [mass] at total
  apply total.trans
  calc
    _  ≤  exp (s*x)*(exp (2*log N)*exp (-D*x)) := by
      apply mul_le_mul size (mul_le_mul_of_nonneg_right pref (exp_nonneg _)) (by positivity) (exp_nonneg _)
    _  ≤  exp (-r*x) := by rw [←exp_add,←exp_add];apply exp_le_exp.mpr;linarith only [save]

#print axioms catalogue
#print axioms advice

end Green39PowerFixedCatalogues
