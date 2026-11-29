import ThetaHardyCriticalBand

/-! Below every fixed square-root height, the cumulative absolute variation dominates p log p. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardySubthresholdMass
open ThetaHardyCriticalBand ThetaHardyQuarterLabels ThetaHardyPrimeExceptionFilter
open ThetaSignedRowRemainder (evenRows)

lemma nesting (p : ℕ) (V : ℕ → ℝ) {a b : ℝ} (ha : 0≤a) :
    band p V a b≤band p V 0 b := by
  apply sum_le_sum
  intro h _
  have l := mul_nonneg ha (sqrt_nonneg (p:ℝ))
  simp only [zero_mul]
  split_ifs <;> grind

theorem diverges {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {c b : ℝ} (hc : 0<c) (hb : 0<b)
    (limits : ∀ a : ℝ,0<a → a≤b → Tendsto (fun i => F i a) l (𝓝 (c*log (b/a))))
    (inc : ∀ a : ℝ,0<a → ∀ᶠ i in l,F i a≤F i 0) :
    Tendsto (fun i => F i 0) l atTop := by
  apply tendsto_atTop.mpr
  intro M
  let d := max 0 (M/c)+1
  have pos : 0<d := by dsimp [d];linarith only [le_max_left 0 (M/c)]
  let a := b/exp d
  have ap : 0<a := div_pos hb (exp_pos _)
  have ab : a≤b := div_le_self hb.le (one_le_exp pos.le)
  have eq : log (b/a)=d := by
    dsimp [a];rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hb.ne',log_exp]
  have less : M<c*log (b/a) := by
    rw [eq,mul_comm,←div_lt_iff₀ hc]
    dsimp [d]
    linarith only [le_max_right 0 (M/c)]
  filter_upwards [(limits a ap ab).eventually (lt_mem_nhds less),inc a ap] with i lo hi
  exact lo.le.trans hi

theorem unsigned {ι : Type*} {l : Filter ι} {p : ι → ℕ}
    (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop) {b : ℝ} (hb : 0<b) :
    Tendsto (fun i => band (p i) (fun h => |(S' h (p i):ℝ)|) 0 b/((p i:ℝ)*log (p i:ℝ))) l atTop := by
  apply diverges (F:=fun i a => band (p i) (fun h => |(S' h (p i):ℝ)|) a b/((p i:ℝ)*log (p i:ℝ)))
    (by positivity : 0<1/π^2) hb (fun _ ha ab => ThetaHardyCriticalBand.unsigned pr P ha ab)
  intro a ha
  filter_upwards [P.eventually_ge_atTop 1] with i hi
  exact div_le_div_of_nonneg_right (nesting _ _ ha.le) (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hi)))

theorem each_sign {b : ℝ} (hb : 0<b) (neg : Bool) :
    Tendsto (fun p : ℕ => band p (fun h => signValue neg*(S' h p:ℝ)) 0 b/((p:ℝ)*log p)) primes atTop := by
  apply diverges (F:=fun (p : ℕ) a => band p (fun h => signValue neg*(S' h p:ℝ)) a b/((p:ℝ)*log p))
    (by positivity : 0<1/(2*π^2)) hb (fun _ ha ab => ThetaHardyCriticalBand.each_sign ha ab neg)
  intro a ha
  filter_upwards [odd] with p hp
  exact div_le_div_of_nonneg_right (nesting _ _ ha.le) (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hp.1.one_lt.le)))

end Arxiv.«2501.03234».ThetaHardySubthresholdMass
#print axioms Arxiv.«2501.03234».ThetaHardySubthresholdMass.unsigned
#print axioms Arxiv.«2501.03234».ThetaHardySubthresholdMass.each_sign
