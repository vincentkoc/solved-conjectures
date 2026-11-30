import Green51TruncatedPoissonLoads
import Green51BalancedTypeEntropy

/-! # A continuous entropy bound for one-sided finite approximations -/

open scoped Pointwise

open Finset Real Filter Green51OccupancyTypes Green51TypedCoordinateMenus
namespace Green51EmptyBinFrontier
open scoped Topology

noncomputable def envelope (t q v : ℝ) :=
  1+q*log q+v*log v+q*log t-t*(1-q-v)

theorem envelope_at_tilt {t : ℝ} (tp : 0<t) : envelope t (share t) (exp (-t))=cost t := by
  rw [cost,penalty_eq tp,log_mul (mul_pos tp (exp_pos t)).ne' (share_pos tp).ne',
    log_mul tp.ne' (exp_pos t).ne',log_exp]
  unfold envelope
  rw [log_exp]
  ring

theorem envelope_limit {ι : Type*} {l : Filter ι} (t q v : ℝ)
    (Q V : ι → ℝ) (hq : Tendsto Q l (𝓝 q)) (hv : Tendsto V l (𝓝 v)) :
    Tendsto (fun i => envelope t (Q i) (V i)) l (𝓝 (envelope t q v)) := by
  have cq : Tendsto (fun i => Q i*log (Q i)) l (𝓝 (q*log q)) :=
    (Real.continuous_mul_log.continuousAt (x:=q)).tendsto.comp hq
  have cv : Tendsto (fun i => V i*log (V i)) l (𝓝 (v*log v)) :=
    (Real.continuous_mul_log.continuousAt (x:=v)).tendsto.comp hv
  exact (((tendsto_const_nhds.add cq).add cv).add (hq.mul_const (log t))).sub
    (((tendsto_const_nhds.sub hq).sub hv).const_mul t)

theorem layer_atom_cap {t x : ℝ} (tp : 0<t) (xp : 0≤x) (i : ℕ) (cap : x≤layer t i) :
    atom_cost (i+2) x≤x*((i+1:ℝ)*log t-t) := by
  by_cases z : x=0
  · simp [z,atom_cost]
  have pos : 0<x := lt_of_le_of_ne xp (Ne.symm z)
  have fac : (0:ℝ)<(i+2).factorial := by exact_mod_cast Nat.factorial_pos _
  have le := mul_le_mul_of_nonneg_right cap fac.le
  rw [layer,div_mul_cancel₀ _ fac.ne'] at le
  have h := Real.log_le_log (mul_pos pos fac) le
  rw [log_mul (exp_pos _).ne' (pow_pos tp _).ne',log_exp,log_pow,Nat.cast_add_one] at h
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) xp

theorem balanced_tail_cap {k : ℕ} (u : Fin k → ℕ) {W : ℕ} (wp : 0<W) (t : ℝ)
    (tp : 0<t) (room : used u≤W) (cap : ∀ i,(u i:ℝ)/W≤layer t i.val) :
    shape_cost (balanced_counts u W)≤envelope t ((holes_units u:ℝ)/W) (1-(used u:ℝ)/W) := by
  have pos : (0:ℝ)<W := by exact_mod_cast wp
  have hu : (∑ i:Fin k,((u i:ℝ)/W)*((i.val+1:ℝ)*log t-t))=
      ((holes_units u:ℝ)/W)*log t-t*((used u:ℝ)/W-(holes_units u:ℝ)/W) := by
    unfold holes_units used
    push_cast
    simp only [sum_div,sum_mul,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  rw [balanced_entropy u wp room,Nat.cast_sub room,sub_div,div_self pos.ne']
  unfold envelope
  have hh := (sum_le_sum (fun (i : Fin k) _ => layer_atom_cap tp
    (show 0≤(u i:ℝ)/W by positivity) i.val (cap i))).trans_eq hu
  linarith only [hh]

end Green51EmptyBinFrontier

#print axioms Green51EmptyBinFrontier.envelope
#print axioms Green51EmptyBinFrontier.envelope_at_tilt
#print axioms Green51EmptyBinFrontier.envelope_limit
#print axioms Green51EmptyBinFrontier.layer_atom_cap
#print axioms Green51EmptyBinFrontier.balanced_tail_cap
