import Green39LogarithmicTestFibres
import Green39ThreeSetCoverCatalogue
import Green39GridSamplingCosts
import Green39GridImageCosts
import Green39ThreeListEntropy
import Green39PrescribedCoverRates

/-! # All unrestricted covers expand two arbitrary sets past coefficient two-thirds -/

open Finset Real Filter Topology Green39ThreeSetScales Green39ContainerTailRates
open Green39IndependentSliceProbability Green39SliceExtensions Green39UniformTestFibres
open Green39GridImageCosts Green39ThreeSetCoverCatalogue
open scoped Classical Pointwise

namespace Green39TwoThirdsExpansion

theorem finite_sum {G : Type*} [Fintype G] (P Q : Finset G → Prop) (k : ℕ) :
    chance Q k ≤ chance P k + chance (fun A => ¬P A ∧ Q A) k := by
  classical
  have sub : good Q k ⊆ good P k ∪ good (fun A => ¬P A ∧ Q A) k := by
    intro A ha
    obtain ⟨sz,yes⟩ := mem_good.mp ha
    by_cases hp : P A
    · exact mem_union_left _ (mem_good.mpr ⟨sz,hp⟩)
    · exact mem_union_right _ (mem_good.mpr ⟨sz,hp,yes⟩)
  unfold chance
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (card_le_card sub).trans (card_union_le ..)) (by positivity)

set_option maxHeartbeats 350000 in
theorem uniform_rate {d : ℝ} (dp : 0<d) (upper : d<2/3) :
    ∀ᶠ k : ℕ in atTop,∀ (G : Type*) [Fintype G] [AddCommGroup G] [DecidableEq G],
      (Fintype.card G).sqrt=k → chance (smallThree (G:=G) k ⌊d*k*log k⌋₊) k ≤ 2/(k:ℝ) := by
  let a := (d+2/3)/2
  have da : d<a := by dsimp [a];linarith
  have a2 : a<2/3 := by dsimp [a];linarith
  have top := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventual_size,Green39PrescribedCoverRates.uniform_tail dp da (by linarith),
    top.eventually (Green39ThreeListEntropy.separation a2),top.eventually_ge_atTop (log 4),eventually_ge_atTop (2:ℕ)]
    with k good fixed gap four two
  intro G _ _ dec eq
  have same : dec = (fun x y : G => Classical.propDecidable (x=y)) := Subsingleton.elim _ _
  subst dec
  let N := Fintype.card G
  let z := log (k:ℝ)
  let t := root z
  let n := ⌊d*k*z⌋₊
  let j := halfLevel t
  let b := branch t
  let K := ⌈z⌉₊
  obtain ⟨zz,tt,lin,poly,power,third⟩ := good
  have kp : 0<k := by omega
  have kk : (0:ℝ)<k := by exact_mod_cast kp
  have one : 1 ≤ t := by dsimp [t,z];linarith
  have square : k*k ≤ N := eq ▸ Nat.sqrt_le _
  have kn : k ≤ N := le_trans (by nlinarith only [kp] : k ≤ k*k) square
  have np : 2 ≤ N := two.trans kn
  have logcap : log (N:ℝ) ≤ 4*z := by
    have h := Green39FewImages.sqrt_log_cap eq kp
    change log (Fintype.card G:ℝ) ≤ 4*log k
    change log 4 ≤ log (k:ℝ) at four
    linarith only [h,four,zz]
  have kpow : t^96=(k:ℝ) := power
  have nc : (n:ℝ) ≤ d*k*z := Nat.floor_le (by positivity)
  have cap : (n:ℝ) ≤ k*z := nc.trans (by nlinarith only [show d ≤ 1 by linarith,mul_nonneg kk.le (zero_le_one.trans zz)])
  have budget : n ≤ K*k := by
    exact_mod_cast cap.trans (by rw [mul_comm];gcongr;exact Nat.le_ceil _ : (k:ℝ)*z ≤ (K:ℝ)*k)
  have bounds := Green39LogarithmicTestFibres.scales zz tt lin poly power cap square logcap
  obtain ⟨stop,fit,bpos,jpos,level,cc⟩ := bounds
  have rare : chance (crowded (G:=G) K n (j+j)) k ≤ exp (-z) := by
    apply (Green39UniformTestFibres.finite_tail (b:=b) (h:=12) kn fit bpos stop).trans
    exact Green39ContainerTailRates.total np jpos (by positivity) level cc
  have order : (N:ℝ) ≤ t^384 := by
    have expbound := (log_le_iff_le_exp (by exact_mod_cast (show 0<N by omega))).mp logcap
    have eq' : exp (4*z)=t^384 := by
      change exp (4*z)=(exp (z/96))^384
      rw [←exp_nat_mul];congr 1;ring
    exact expbound.trans eq'.le
  obtain ⟨sk,H,first,second⟩ := Green39GridSamplingCosts.tests tt kpow order
  obtain ⟨rich,last,vv⟩ := Green39GridImageCosts.costs (N:=N) tt zz kpow (by omega) logcap
  have code := Green39ThreeListEntropy.code_bound np zz one logcap (rounded one 32).2 vv
  let E := exp (5*z-exp ((1-a)*z)/z)
  have fixed' : ∀ B : Finset G,B.card ≤ n → chance (fun A => A+B=univ) k ≤ E := by
    intro B sz
    exact fixed G eq B sz
  have last' (m : ℕ) (km : k ≤ m) (mn : m ≤ n) :
      Fintype.card G*(m-imagesNeeded t)^(lastLength t z) < m^(lastLength t z) :=
    last m km ((by exact_mod_cast mn : (m:ℝ) ≤ n).trans cap)
  have clean := clean_tail (k:=k) (G:=G) (K:=K) (n:=n) (s:=probes t) (H:=192) (M:=j+j)
    (r:=imagesNeeded t) (v:=lastLength t z) (E:=E) (show 0 ≤ E from exp_nonneg _) fixed' kp square
    budget sk H rich first second last'
  have full : chance (fun A : Finset G => ¬crowded K n (j+j) A ∧ smallThree k n A) k ≤ exp (-z) := by
    apply clean.trans
    apply (mul_le_mul_of_nonneg_right code (show 0 ≤ E from exp_nonneg _)).trans
    change exp (20000000*t^32*z^3)*exp (5*z-exp ((1-a)*z)/z) ≤ exp (-z)
    rw [←exp_add,show t^32=exp (z/3) from third]
    exact exp_le_exp.mpr gap
  apply (finite_sum (crowded (G:=G) K n (j+j)) (smallThree k n) k).trans
  have sum := add_le_add rare full
  rw [show exp (-z)=1/(k:ℝ) by rw [exp_neg,show exp z=(k:ℝ) from exp_log kk,one_div]] at sum
  exact sum.trans_eq (by ring)

#print axioms finite_sum
#print axioms uniform_rate

end Green39TwoThirdsExpansion
