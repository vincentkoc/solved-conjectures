import Green51EmptyBinParameters
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Positive multiplicities in the tilted occupancy distribution -/

open scoped Pointwise

open Finset Real Filter
namespace Green51EmptyBinFrontier
open scoped Topology

noncomputable def layer (t : ℝ) (i : ℕ) := exp (-t)*t^(i+1)/((i+2).factorial:ℝ)

theorem layer_pos {t : ℝ} (tp : 0<t) (i : ℕ) : 0<layer t i := by unfold layer;positivity

theorem exponential_series (t : ℝ) : HasSum (fun i : ℕ => t^i/(i.factorial:ℝ)) (exp t) := by
  simpa only [←Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp t

theorem mass_series {t : ℝ} (tp : 0<t) :
    HasSum (layer t) (exp (-t)/t*(exp t-1-t)) := by
  have h := ((hasSum_nat_add_iff' 2).mpr (exponential_series t)).mul_left (exp (-t)/t)
  rw [show exp (-t)/t*(exp t-1-t)=exp (-t)/t*(exp t-∑ i∈range 2,t^i/(i.factorial:ℝ)) by
    norm_num [sum_range_succ] <;> ring_nf <;> simp]
  apply h.congr_fun
  intro i
  unfold layer
  rw [show t^(i+2)=t^(i+1)*t by rw [←pow_succ]]
  field_simp

theorem load_series {t : ℝ} (tp : 0<t) :
    HasSum (fun i : ℕ => (i+2:ℝ)*layer t i) (1-exp (-t)) := by
  have h := ((hasSum_nat_add_iff' 1).mpr (exponential_series t)).mul_left (exp (-t))
  rw [show 1-exp (-t)=exp (-t)*(exp t-∑ i∈range 1,t^i/(i.factorial:ℝ)) by
    simp only [sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
    rw [exp_neg];field_simp]
  apply h.congr_fun
  intro i
  unfold layer
  rw [show (i+2).factorial=(i+2)*(i+1).factorial by exact Nat.factorial_succ _]
  push_cast
  field_simp
  <;> ring

theorem hole_series {t : ℝ} (tp : 0<t) :
    HasSum (fun i : ℕ => (i+1:ℝ)*layer t i) (share t) := by
  have h := (load_series tp).sub (mass_series tp)
  rw [show share t=1-exp (-t)-exp (-t)/t*(exp t-1-t) by
    unfold share;rw [exp_neg];field_simp;ring]
  apply h.congr_fun
  intro i
  ring

theorem partial_hole {t : ℝ} (tp : 0<t) (k : ℕ) : (∑ i∈range k,(i+1:ℝ)*layer t i)≤ share t := by
  exact sum_le_hasSum _ (fun i _ => mul_nonneg (by positivity) (layer_pos tp i).le) (hole_series tp)

theorem partial_load {t : ℝ} (tp : 0<t) (k : ℕ) : (∑ i∈range k,(i+2:ℝ)*layer t i)≤1-exp (-t) := by
  exact sum_le_hasSum _ (fun i _ => mul_nonneg (by positivity) (layer_pos tp i).le) (load_series tp)

end Green51EmptyBinFrontier

#print axioms Green51EmptyBinFrontier.layer
#print axioms Green51EmptyBinFrontier.layer_pos
#print axioms Green51EmptyBinFrontier.exponential_series
#print axioms Green51EmptyBinFrontier.mass_series
#print axioms Green51EmptyBinFrontier.load_series
#print axioms Green51EmptyBinFrontier.hole_series
#print axioms Green51EmptyBinFrontier.partial_hole
#print axioms Green51EmptyBinFrontier.partial_load
