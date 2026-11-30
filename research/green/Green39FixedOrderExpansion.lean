import Green39ManyTestFibreCosts
import Green39ManySetCoverCatalogue
import Green39ManyGridCosts
import Green39ManyImageCosts
import Green39ManyListEntropy
import Green39TwoThirdsExpansion

/-! # Expansion past h/(h+1) from below for h independently chosen test sets -/

open Finset Real Filter Topology Green39ManyTestScales Green39ContainerTailRates
open Green39IndependentSliceProbability Green39SliceExtensions Green39UniformTestFibres
open Green39ManyImageCosts Green39ManySetCoverCatalogue
open scoped Classical Pointwise

namespace Green39FixedOrderExpansion

set_option maxHeartbeats 450000 in
theorem uniform_rate (h : ℕ) (hp : 0<h) {d : ℝ} (dp : 0<d) (upper : d<1-1/((h:ℝ)+1)) :
    ∀ᶠ k : ℕ in atTop,∀ (G : Type*) [Fintype G] [AddCommGroup G] [DecidableEq G],
      (Fintype.card G).sqrt=k → chance (smallMany (G:=G) k h ⌊d*k*log k⌋₊) k ≤ 2/(k:ℝ) := by
  let beta := 1/((h:ℝ)+1)
  let a := (d+(1-beta))/2
  have da : d<a := by dsimp [a,beta];linarith
  have ag : a<1-beta := by dsimp [a,beta];linarith
  have bpos : 0<beta := by dsimp [beta];positivity
  let P := (limit h)^h
  have pp : 0<P := pow_pos (Nat.succ_pos _) _
  let V : ℝ := 24*(P:ℝ)+1
  let Ecost : ℝ := 8*(2*h+V)
  let C := max (2:ℝ) ((100*((degree h+2:ℕ):ℝ)+100) + 4*(2:ℝ)^h + (limit h:ℝ) + 4*(P:ℝ))
  have Cpos : 0<C := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left ..)
  have Vpos : 0≤V := by dsimp [V];positivity
  have Epos : 0≤Ecost := by dsimp [Ecost];positivity
  have top := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [size h C Cpos,Green39PrescribedCoverRates.uniform_tail dp da (by linarith only [ag,bpos]),
    top.eventually (Green39ManyListEntropy.separation bpos.le Epos ag),top.eventually_ge_atTop (log 4),eventually_ge_atTop (2:ℕ)]
    with k good fixed gap four two
  intro G _ _ dec eq
  have same : dec = (fun x y : G => Classical.propDecidable (x=y)) := Subsingleton.elim _ _
  subst dec
  let N := Fintype.card G
  let z := log (k:ℝ)
  let t := root h z
  let n := ⌊d*k*z⌋₊
  let j := half t
  let b := branches t
  let K := ⌈z⌉₊
  obtain ⟨zz,large,lin,poly,power,smallPow⟩ := good
  have kp : 0<k := by omega
  have kk : (0:ℝ)<k := by exact_mod_cast kp
  change C≤t at large
  have bound : (100*((degree h+2:ℕ):ℝ)+100)+4*(2:ℝ)^h+(limit h:ℝ)+4*(P:ℝ)≤t := (le_max_right ..).trans large
  have tt : 1<t := by dsimp [C] at large;exact lt_of_lt_of_le (by norm_num : (1:ℝ)<2) ((le_max_left ..).trans large)
  have one := tt.le
  have square : k*k ≤ N := eq ▸ Nat.sqrt_le _
  have kn : k ≤ N := le_trans (by nlinarith only [kp] : k ≤ k*k) square
  have np : 2 ≤ N := two.trans kn
  have logcap : log (N:ℝ) ≤ 4*z := by
    have h := Green39FewImages.sqrt_log_cap eq kp
    change log (Fintype.card G:ℝ) ≤ 4*log k
    change log 4 ≤ log (k:ℝ) at four
    linarith only [h,four,zz]
  have kpow : t^(degree h)=(k:ℝ) := power
  have nc : (n:ℝ) ≤ d*k*z := Nat.floor_le (by positivity)
  have cap : (n:ℝ) ≤ k*z := nc.trans (by nlinarith only [show d ≤ 1 by linarith only [da,ag,bpos],mul_nonneg kk.le (zero_le_one.trans zz)])
  have budget : n ≤ K*k := by
    exact_mod_cast cap.trans (by rw [mul_comm];gcongr;exact Nat.le_ceil _ : (k:ℝ)*z ≤ (K:ℝ)*k)
  have pos2 : (0:ℝ)≤(2:ℝ)^h := by positivity
  have bounds := Green39ManyTestFibreCosts.scales (show 4≤degree h by dsimp [degree];omega) zz
    (show 100*((degree h+2:ℕ):ℝ)+100≤t by linarith only [bound,pos2,Nat.cast_nonneg (α:=ℝ) (limit h),Nat.cast_nonneg (α:=ℝ) P])
    lin poly kpow cap square logcap
  obtain ⟨stop,fit,bpos',jpos,level,cc⟩ := bounds
  have rare : chance (crowded (G:=G) K n (j+j)) k ≤ exp (-z) := by
    apply (Green39UniformTestFibres.finite_tail (b:=b) (h:=degree h+2) kn fit bpos' stop).trans
    exact Green39ContainerTailRates.total np jpos (by positivity) level cc
  have order : (N:ℝ) ≤ t^(4*degree h) := by
    have expbound := (log_le_iff_le_exp (by exact_mod_cast (show 0<N by omega))).mp logcap
    have dr : (0:ℝ)<degree h := by dsimp [degree];positivity
    have eq' : exp (4*z)=t^(4*degree h) := by
      change exp (4*z)=(exp (z/degree h))^(4*degree h)
      rw [←exp_nat_mul];push_cast;congr 1;field_simp
    exact expbound.trans eq'.le
  have depth0 := Nat.cast_nonneg (α:=ℝ) (degree h+2)
  have cost0 := Nat.cast_nonneg (α:=ℝ) (limit h)
  have p0 := Nat.cast_nonneg (α:=ℝ) P
  obtain ⟨sp,sk,H,thin⟩ := Green39ManyGridCosts.tests hp tt (by linarith only [bound,depth0,cost0,p0])
    (by linarith only [bound,depth0,p0,pos2]) kpow order
  obtain ⟨rich,last,vv⟩ := Green39ManyImageCosts.costs (N:=N) hp pp one (by linarith only [bound,depth0,cost0,pos2])
    zz kpow (by omega) logcap
  have code := Green39ManyListEntropy.code_bound (h:=h) np zz one Vpos logcap (Green39ThreeSetScales.rounded one 8).2 vv
  let E := exp (5*z-exp ((1-a)*z)/z)
  have fixed' : ∀ B : Finset G,B.card ≤ n → chance (fun A => A+B=univ) k ≤ E := by
    intro B sz
    exact fixed G eq B sz
  have last' (m : ℕ) (km : k ≤ m) (mn : m ≤ n) :
      Fintype.card G*(m-images h P t)^(lastLength P t z) < m^(lastLength P t z) :=
    last m km ((by exact_mod_cast mn : (m:ℝ) ≤ n).trans cap)
  have clean := clean_tail (k:=k) (h:=h) (G:=G) (K:=K) (n:=n) (s:=probes t) (H:=limit h) (M:=j+j)
    (r:=images h P t) (v:=lastLength P t z) (E:=E) (exp_nonneg _) fixed' kp square budget sp sk H rich thin last'
  have full : chance (fun A : Finset G => ¬crowded K n (j+j) A ∧ smallMany k h n A) k ≤ exp (-z) := by
    apply clean.trans
    apply (mul_le_mul_of_nonneg_right code (show 0≤E from exp_nonneg _)).trans
    change exp (Ecost*t^8*z^3)*exp (5*z-exp ((1-a)*z)/z) ≤ exp (-z)
    rw [←exp_add,show t^8=exp (beta*z) by simpa [beta,div_eq_inv_mul] using smallPow]
    exact exp_le_exp.mpr gap
  apply (Green39TwoThirdsExpansion.finite_sum (crowded (G:=G) K n (j+j)) (smallMany k h n) k).trans
  have sum := add_le_add rare full
  rw [show exp (-z)=1/(k:ℝ) by rw [exp_neg,show exp z=(k:ℝ) from exp_log kk,one_div]] at sum
  exact sum.trans_eq (by ring)

#print axioms uniform_rate

end Green39FixedOrderExpansion
