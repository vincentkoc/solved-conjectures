import Erdos478CriticalFactorialWindowImages

/-! # Arbitrarily slowly diverging losses at the factorial Farey endpoint -/
namespace Erdos478.LogFarey
open Finset Real Filter Topology AnchorQuotients RisingOverlaps
open scoped Classical
noncomputable section

theorem scale_grows : Tendsto logScale atTop atTop := by
  have zero := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have pos : ∀ᶠ p : ℕ in atTop,0<log (p:ℝ)/(p:ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with p h
    exact div_pos (log_pos (Nat.one_lt_cast.mpr (by omega))) (Nat.cast_pos.mpr (by omega))
  have above : Tendsto (fun p : ℕ => log (p:ℝ)/(p:ℝ)) atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨zero,pos⟩
  change Tendsto (fun p : ℕ => (p:ℝ)/log p) atTop atTop
  simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp above

def cappedBudget (B : ℕ → ℕ) (p : ℕ) := min (B p) ⌊(logScale p)^(1/10:ℝ)⌋₊
def chosenLevel (B : ℕ → ℕ) (p : ℕ) := Nat.log 4 (cappedBudget B p)
def chosenIndices (B : ℕ → ℕ) (p : ℕ) := fareyIntervals p (limits (chosenLevel B p) p) (span p)

theorem base_grows : Tendsto (fun p => (logScale p)^(1/10:ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp scale_grows

theorem budget_grows {B : ℕ → ℕ} (b : Tendsto B atTop atTop) : Tendsto (cappedBudget B) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [b.eventually_ge_atTop n,(tendsto_nat_floor_atTop.comp base_grows).eventually_ge_atTop n] with p h k
  exact le_min h k

theorem chosen_grows {B : ℕ → ℕ} (b : Tendsto B atTop atTop) : Tendsto (chosenLevel B) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [(budget_grows b).eventually_ge_atTop (4^n)] with p h
  exact (Nat.le_log_iff_pow_le (by decide) (ne_of_gt ((show 0<(4:ℕ)^n by positivity).trans_le h))).mpr h

theorem chosen_geometry {B : ℕ → ℕ} (b : Tendsto B atTop atTop) :
    ∀ᶠ p : ℕ in atTop,
    (4:ℝ)^(chosenLevel B p)≤B p ∧ 8≤(logScale p)^(1/10:ℝ)/(2:ℝ)^(chosenLevel B p) := by
  filter_upwards [(budget_grows b).eventually_ge_atTop 1,base_grows.eventually_ge_atTop 64] with p large huge
  let k := chosenLevel B p
  let w := (logScale p)^(1/10:ℝ)
  have h : 4^k≤cappedBudget B p := Nat.pow_log_le_self 4 (by omega)
  have hb : 4^k≤B p := h.trans (min_le_left ..)
  have hw : (4:ℝ)^k≤w := (show (4:ℝ)^k≤⌊w⌋₊ by exact_mod_cast h.trans (min_le_right ..)).trans
    (Nat.floor_le (by change 0≤(logScale p)^(1/10:ℝ);linarith only [huge]))
  have sq : ((2:ℝ)^k)^2=(4:ℝ)^k := by rw [←pow_mul,Nat.mul_comm k 2,pow_mul];norm_num
  refine ⟨by exact_mod_cast hb,(le_div_iff₀ (by positivity)).mpr ?_⟩
  change 8*(2:ℝ)^k≤w
  have w64 : 64≤w := huge
  by_cases t : (2:ℝ)^k≤8
  · linarith
  · nlinarith only [hw,sq,mul_nonneg (show 0≤(2:ℝ)^k by positivity) (sub_nonneg.mpr (le_of_not_ge t))]

def shareLoss (k : ℕ) : ℝ := 3/(4:ℝ)^k+1/sqrt ((8:ℝ)^k)

theorem loss_decay : Tendsto shareLoss atTop (𝓝 0) := by
  have a : Tendsto (fun k : ℕ => (3:ℝ)/4^k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have b : Tendsto (fun k : ℕ => (1:ℝ)/sqrt ((8:ℝ)^k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<8)))
  change Tendsto (fun k : ℕ => (3:ℝ)/4^k+1/sqrt ((8:ℝ)^k)) atTop (𝓝 0)
  simpa only [add_zero] using a.add b

/-- An arbitrary divergent integer schedule can grow as slowly and as irregularly as desired.
Its values and the input sets are fixed before testing the prime for exceptional collisions. -/
theorem slow_endpoint (B : ℕ → ℕ) (diverges : Tendsto B atTop atTop) :
    Tendsto (fun X : ℕ => (((Nat.primesLE X).filter (fun p => ¬Good (chosenLevel B) p)).card:ℝ)/X.primeCounting) atTop (𝓝 0) ∧
    Tendsto (fun p => shareLoss (chosenLevel B p)) atTop (𝓝 0) ∧
    ∀ᶠ p : ℕ in atTop,p.Prime → Good (chosenLevel B) p →
      let I := chosenIndices B p
      I⊆Ico 1 p ∧ (logScale p)^(2/5:ℝ)≤2304*(B p:ℝ)*I.card ∧
      (I.card:ℝ)-((I.image fun i => i.factorial%p).card:ℝ)≤I.card*shareLoss (chosenLevel B p) := by
  refine ⟨maximal_density (chosen_grows diverges),loss_decay.comp (chosen_grows diverges),?_⟩
  filter_upwards [chosen_geometry diverges,eventually_ge_atTop 4,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1] with p geom big lp
  intro pr reg
  obtain ⟨host,_,area,loss⟩ := critical_intervals pr big lp reg le_rfl geom.2
  have A := (div_le_iff₀ (by positivity)).mp area
  refine ⟨host,?_,loss⟩
  have step := mul_le_mul_of_nonneg_left geom.1 (by positivity : 0≤2304*((chosenIndices B p).card:ℝ))
  change (logScale p)^(2/5:ℝ)≤2304*(B p:ℝ)*(chosenIndices B p).card
  change (logScale p)^(2/5:ℝ)≤2304*((chosenIndices B p).card:ℝ)*4^(chosenLevel B p) at A
  nlinarith only [A,step]

#print axioms chosen_geometry
#print axioms slow_endpoint
end
end Erdos478.LogFarey
