import Green51IteratedBudgetRate
import Mathlib.Tactic

/-! # The logarithmic cost of increasing a representation threshold -/

open scoped Pointwise

open Filter Topology
namespace Green51PopularGraphDimensions
open scoped Classical

def multiplicity_cost (j : ℕ) := Nat.log 2 ((j+2)*2^j+5)+1

theorem budget_power (j : ℕ) : (j+2)*2^j≤2^(2*j+1) := by
  have small : j+2≤2^(j+1) := Nat.lt_pow_self (by decide : 1<2)
  calc
    _ ≤ 2^(j+1)*2^j := Nat.mul_le_mul_right _ small
    _ = _ := by rw [←pow_add];congr 1;omega

theorem cost_sharp (j : ℕ) : multiplicity_cost j≤j+Nat.log 2 (j+7)+2 := by
  have small : j+7≤2^(Nat.log 2 (j+7)+1) := (Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) (j+7)).le
  have p : 1≤2^j := Nat.one_le_pow _ _ (by decide)
  have bound : (j+2)*2^j+5≤2^(j+(Nat.log 2 (j+7)+1)) := by
    rw [pow_add]
    nlinarith only [Nat.mul_le_mul_left (2^j) small,p]
  have log := Nat.log_mono_right (b:=2) bound
  rw [Nat.log_pow (by decide)] at log
  unfold multiplicity_cost;omega

theorem cost_linear (j : ℕ) : multiplicity_cost j≤2*j+4 := by
  have p' : 2≤2^(2*j+1) := by simpa using (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤2*j+1 by omega))
  have bound : (j+2)*2^j+5≤2^(2*j+3) := by
    rw [show 2*j+3=(2*j+1)+2 by omega,pow_add]
    nlinarith only [budget_power j,p']
  have log := Nat.log_mono_right (b:=2) bound
  rw [Nat.log_pow (by decide)] at log
  unfold multiplicity_cost;omega

theorem budget_room {n m j : ℕ} (pos : 0<n) (span : n≤2*m+1) (fit : 2*j+5≤Nat.log 2 n) :
    2*((j+2)*2^j)≤ m ∧ j< m := by
  have a : 2^(2*j+5)≤n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mp fit
  rw [show 2*j+5=(2*j+1)+4 by omega,pow_add] at a
  have one : 1≤2^j := Nat.one_le_pow _ _ (by decide)
  have jb : j+2≤(j+2)*2^j := by simpa using Nat.mul_le_mul_left (j+2) one
  have bb := budget_power j
  constructor <;> omega

theorem degree_room (n j : ℕ→ℕ) (hn : Tendsto n atTop atTop)
    (slow : Tendsto (fun i => (j i:ℝ)/(Nat.log 2 (n i):ℝ)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, 2*j i+5≤Nat.log 2 (n i) := by
  have hl := Green51BirthdayFlatBound.log_grows.comp hn
  filter_upwards [hl.eventually_ge_atTop 12,slow.eventually_lt_const (show (0:ℝ)<1/4 by norm_num)] with i large small
  change 12≤Nat.log 2 (n i) at large
  have p : (0:ℝ)<Nat.log 2 (n i) := by exact_mod_cast (by omega : 0<Nat.log 2 (n i))
  have bound := (div_lt_iff₀ p).mp small
  have int : 4*j i≤Nat.log 2 (n i) := by
    have r : 4*(j i:ℝ)≤Nat.log 2 (n i) := by linarith
    exact_mod_cast r
  omega

end Green51PopularGraphDimensions

#print axioms Green51PopularGraphDimensions.multiplicity_cost
#print axioms Green51PopularGraphDimensions.budget_power
#print axioms Green51PopularGraphDimensions.cost_sharp
#print axioms Green51PopularGraphDimensions.cost_linear
#print axioms Green51PopularGraphDimensions.budget_room
#print axioms Green51PopularGraphDimensions.degree_room
