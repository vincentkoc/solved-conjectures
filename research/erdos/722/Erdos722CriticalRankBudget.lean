import Erdos722IntersectingDirectionLoads

/-! The combined point-load budget is strictly below the local-lemma
threshold at every fixed rank at least fourteen. -/
namespace Erdos722.CriticalOrbitPacking
open Filter Topology
noncomputable section

def totalLoad (v r : ℕ) : ℝ := stableLoad v r+disjointLoad v r+(r-1:ℕ)*(remainderWeight r:ℝ)/v

def limitingLoad (r : ℕ) : ℝ := (2*r:ℕ)*(1/2:ℝ)^r+2*((2*r:ℕ):ℝ)/((2*r).choose r:ℝ)

theorem total_load_limit {r : ℕ} (hr : 2≤r) :
    Tendsto (fun v : ℕ => totalLoad v r) atTop (𝓝 (limitingLoad r)) := by
  simpa only [totalLoad,limitingLoad,add_zero] using
    ((stable_load_limit hr).add (disjoint_load_limit r)).add
      (tendsto_const_div_atTop_nhds_zero_nat ((r-1:ℕ)*(remainderWeight r:ℝ)))

theorem central_room {r : ℕ} (hr : 6≤r) : 8*2^r≤(2*r).choose r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have left : (2*r).choose r≤(2*r+1).choose r := Nat.choose_le_choose _ (by omega)
    have right : (2*r).choose r≤(2*r+1).choose (r+1) := by rw [Nat.choose_succ_succ];omega
    calc
      _ = 8*2^r+8*2^r := by rw [pow_succ];ring
      _ ≤ (2*r+1).choose r+(2*r+1).choose (r+1) := Nat.add_le_add (ih.trans left) (ih.trans right)
      _ = _ := by rw [show 2*(r+1)=(2*r+1)+1 by omega];exact (Nat.choose_succ_succ (2*r+1) r).symm

theorem exponential_room {r : ℕ} (hr : 14≤r) : 80*r^2<2^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have big : 3*r≤r*r := Nat.mul_le_mul_right r (by omega)
    have grow : (r+1)^2≤2*r^2 := by nlinarith
    calc
      _ ≤ 2*(80*r^2) := by nlinarith
      _ < 2*2^r := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = _ := by rw [pow_succ,Nat.mul_comm]

theorem limiting_budget {r : ℕ} (hr : 14≤r) : 8*((4*r:ℕ):ℝ)*limitingLoad r<1 := by
  have room : (8:ℝ)*2^r≤(2*r).choose r := by exact_mod_cast central_room (by omega : 6≤r)
  have strict : 80*(r:ℝ)^2<(2:ℝ)^r := by exact_mod_cast exponential_room hr
  have denom : 0<(8:ℝ)*2^r := by positivity
  unfold limitingLoad
  rw [div_pow,one_pow]
  calc
    _ ≤ 8*((4*r:ℕ):ℝ)*(((2*r:ℕ):ℝ)*(1/2^r)+2*((2*r:ℕ):ℝ)/(8*2^r)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add le_rfl
      exact div_le_div_of_nonneg_left (by positivity) denom room
    _ = 80*(r:ℝ)^2/2^r := by push_cast;ring
    _ < 1 := (div_lt_one (by positivity)).mpr strict

theorem eventual_load_budget {r : ℕ} (hr : 14≤r) :
    ∀ᶠ v : ℕ in atTop,8*((4*r:ℕ):ℝ)*totalLoad v r≤1 := by
  have lim := (tendsto_const_nhds (x:=8*((4*r:ℕ):ℝ))).mul (total_load_limit (r:=r) (by omega))
  exact (lim.eventually_lt_const (limiting_budget hr)).mono (fun _ h => h.le)

theorem totalLoad_nonneg (v r : ℕ) : 0≤totalLoad v r := by
  unfold totalLoad stableLoad disjointLoad capacity
  positivity

#print axioms total_load_limit
#print axioms central_room
#print axioms exponential_room
#print axioms limiting_budget
#print axioms eventual_load_budget
end
end Erdos722.CriticalOrbitPacking
