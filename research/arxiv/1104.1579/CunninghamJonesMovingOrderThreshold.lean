import CunninghamJonesOrderHeight
import CunninghamJonesLogarithmicBudget
import Mathlib.Data.Nat.Sqrt

/-! Construct a degree-dependent loss for any prescribed subquadratic logarithmic window. -/
namespace CunninghamChain.JonesFactorCounting
open Filter Finset
open scoped Topology Classical
noncomputable section

theorem order_height_upper (k : ℕ) : orderHeight k≤2^(14*(k+2)) := by
  calc orderHeight k ≤ (2^(k+2))^12*2^k := by
         apply Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=k+2)).le _)
       _ = 2^((k+2)*12+k) := by rw [←pow_mul,←pow_add]
       _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem height_monotone : Monotone orderHeight := by
  intro a b le
  unfold orderHeight
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 12) (Nat.pow_le_pow_right (by decide) le)

def paysThrough (H : ℕ→ℕ) (q b : ℕ) : Prop :=
  ∀ t : ℕ, orderHeight 0≤t → q≤H t → orderHeight ((q.sqrt+1)*b)≤t

def tailoredLoss (H : ℕ→ℕ) (q : ℕ) := Nat.findGreatest (paysThrough H q) q

theorem tailored_loss_pays (H : ℕ→ℕ) (q : ℕ) : paysThrough H q (tailoredLoss H q) := by
  apply Nat.findGreatest_spec (P:=paysThrough H q) (Nat.zero_le q)
  intro t pos _
  simpa using pos

theorem window_height_budget {H : ℕ→ℕ}
    (small : ∀ b : ℕ, ∀ᶠ t : ℕ in atTop, b^2*H t≤(Nat.log 2 t)^2) (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, orderHeight (((H t).sqrt+1)*b)≤t := by
  filter_upwards [small (28*b),log_two_tendsto.eventually_ge_atTop (28*(b+2)),
    eventually_ge_atTop (1:ℕ)] with t paid high tp
  have sq := (Nat.mul_le_mul_left ((28*b)^2) (Nat.sqrt_le' (H t))).trans paid
  rw [←mul_pow] at sq
  have low := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp sq
  exact (order_height_upper _).trans ((Nat.pow_le_pow_right (by decide : 0<2)
    (show 14*(((H t).sqrt+1)*b+2)≤Nat.log 2 t by nlinarith only [low,high])).trans
    (Nat.pow_log_le_self _ (by omega)))

theorem tailored_loss_grows {H : ℕ→ℕ}
    (small : ∀ b : ℕ, ∀ᶠ t : ℕ in atTop, b^2*H t≤(Nat.log 2 t)^2) :
    Tendsto (tailoredLoss H) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨start,cover⟩ := eventually_atTop.mp (window_height_budget small b)
  let old := (range start).sup H
  filter_upwards [eventually_ge_atTop (old+1),eventually_ge_atTop b] with q past big
  apply Nat.le_findGreatest big
  intro t _ mem
  have late : start≤t := by
    by_contra! early
    have used : H t≤old := le_sup (s:=range start) (f:=H) (mem_range.mpr early)
    omega
  exact (height_monotone (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt mem) 1))).trans
    (cover t late)

theorem subquadratic_log_budget {H : ℕ→ℕ}
    (small : Tendsto (fun t : ℕ => (H t:ℝ)/(Nat.log 2 t:ℝ)^2) atTop (𝓝 0)) (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, b^2*H t≤(Nat.log 2 t)^2 := by
  have ev := (small.const_mul ((b:ℝ)^2)).eventually (gt_mem_nhds (by simp : (b:ℝ)^2*0<1))
  filter_upwards [ev,log_two_tendsto.eventually_gt_atTop 0] with t h pos
  have p : (0:ℝ)<(Nat.log 2 t:ℝ) := by exact_mod_cast pos
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h.le

#print axioms tailored_loss_grows
#print axioms subquadratic_log_budget
end
end CunninghamChain.JonesFactorCounting
