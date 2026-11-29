import Green51ExceptionalSizeCounts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semifield

/-! # The ordinary prime number theorem at the seven fixed dilations -/

open scoped Pointwise

namespace Green51RootSizeSieve

open Filter Topology Real Finset

def PrimeCountLaw := Tendsto (fun X : ℕ => (X.primeCounting:ℝ)*log X/X) atTop (𝓝 1)

theorem quotient_rate {s : ℕ} (hs : 0<s) :
    Tendsto (fun X : ℕ => ((X/s:ℕ):ℝ)/X) atTop (𝓝 (1/(s:ℝ))) := by
  have sr : (0:ℝ)<s := by exact_mod_cast hs
  have h := (tendsto_nat_floor_div_atTop (R:=ℝ)).comp
    (tendsto_natCast_atTop_atTop.atTop_div_const sr)
  convert h.div_const (s:ℝ) using 1
  funext X
  simp only [Function.comp_apply,Nat.floor_div_eq_div]
  by_cases x : (X:ℝ)=0 <;> field_simp [x,sr.ne']

theorem log_quotient_rate {s : ℕ} (hs : 0<s) :
    Tendsto (fun X : ℕ => log ((X/s:ℕ):ℝ)/log X) atTop (𝓝 1) := by
  have sr : (0:ℝ)<s := by exact_mod_cast hs
  have h := (continuousAt_log (by positivity : (1/(s:ℝ))≠0)).tendsto.comp (quotient_rate hs)
  have small := h.div_atTop (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have conv := (tendsto_const_nhds (f:=atTop) (x:=(1:ℝ))).add small
  rw [add_zero] at conv
  apply conv.congr'
  filter_upwards [(Nat.tendsto_div_const_atTop hs.ne').eventually (eventually_gt_atTop 0),eventually_gt_atTop 1] with X hy hx
  have y : (0:ℝ)<(X/s:ℕ) := by exact_mod_cast hy
  have z : (1:ℝ)<X := by exact_mod_cast hx
  change 1+log (((X/s:ℕ):ℝ)/X)/log X=_
  rw [log_div y.ne' (by linarith)]
  field_simp [(log_pos z).ne']
  <;> ring

theorem dilated_count (pnt : PrimeCountLaw) {s : ℕ} (hs : 0<s) :
    Tendsto (fun X : ℕ => ((X/s).primeCounting:ℝ)*log X/X) atTop (𝓝 (1/(s:ℝ))) := by
  have qt := Nat.tendsto_div_const_atTop hs.ne'
  have a := (pnt.comp qt).mul (quotient_rate hs)
  have h := a.div (log_quotient_rate hs) (by norm_num)
  simp only [one_mul,div_one] at h
  apply h.congr'
  filter_upwards [qt.eventually (eventually_gt_atTop 1),eventually_gt_atTop 1] with X hy hx
  have y : (1:ℝ)<(X/s:ℕ) := by exact_mod_cast hy
  have z : (1:ℝ)<X := by exact_mod_cast hx
  change _*log ((X/s:ℕ):ℝ)/((X/s:ℕ):ℝ)*(((X/s:ℕ):ℝ)/X)/(log ((X/s:ℕ):ℝ)/log X)=_
  field_simp [(log_pos y).ne',(log_pos z).ne',(show 0<((X/s:ℕ):ℝ) by linarith).ne',
    (show (0:ℝ)<X by linarith).ne']

theorem main_rate (pnt : PrimeCountLaw) :
    Tendsto (fun X : ℕ => ((∑ s∈small, (X/s).primeCounting:ℕ):ℝ)*log X/X) atTop (𝓝 (773/315:ℝ)) := by
  have h := tendsto_finsetSum small (fun s hs => dilated_count pnt (small_range hs).1)
  have val : (∑ s∈small, 1/(s:ℝ))=773/315 := by norm_num [small,Finset.sum_insert]
  rw [val] at h
  convert h using 1
  funext X
  simp only [Nat.cast_sum,Finset.sum_mul,Finset.sum_div]

end Green51RootSizeSieve

#print axioms Green51RootSizeSieve.PrimeCountLaw
#print axioms Green51RootSizeSieve.quotient_rate
#print axioms Green51RootSizeSieve.log_quotient_rate
#print axioms Green51RootSizeSieve.dilated_count
#print axioms Green51RootSizeSieve.main_rate
