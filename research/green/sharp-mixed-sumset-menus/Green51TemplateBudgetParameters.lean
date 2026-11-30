import Green51ThinTemplateCatalogues
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Binary cube sizes for an arbitrarily small exponential menu budget -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles
namespace Green51SharpMixedMenus
open scoped Classical

def levels (h : ℕ) := 2*h+6
def marked (h r : ℕ) := 2^(h+6+r)
def budget (h r : ℕ) := 2^h*marked h r
abbrev space_group (h r : ℕ) := Cube (marked h r+levels h) × Cube r
noncomputable def menu (h r : ℕ) := catalogue (marked h r) (levels h) r

theorem index_size (h r : ℕ) : budget h r=2^(levels h+r) := by
  unfold budget marked levels
  rw [←pow_add];congr 1;omega

theorem parent_card (h r : ℕ) : Fintype.card (space_group h r)=2^(marked h r)*budget h r := by
  simp [space_group,Cube,index_size,pow_add,mul_assoc]

theorem marked_positive (h r : ℕ) : 0< marked h r := by unfold marked;positivity

theorem size_relation {h : ℕ} (hp : 0<h) (r : ℕ) :
    marked h r<budget h r ∧ budget h r-marked h r=(2^h-1)*marked h r := by
  have big : 1<2^h := Nat.one_lt_two_pow_iff.mpr hp.ne'
  unfold budget
  exact ⟨by simpa using Nat.mul_lt_mul_of_pos_right big (marked_positive h r),by rw [Nat.sub_mul,one_mul]⟩

theorem sample_room (h r : ℕ) : budget h r≤Fintype.card (space_group h r) ∧
    2^(marked h r)≤Fintype.card (space_group h r) := by
  rw [parent_card]
  have ap : 0<2^(marked h r) := by positivity
  have bp : 0<budget h r := by rw [index_size];positivity
  constructor <;> nlinarith only [Nat.mul_le_mul_right (budget h r) ap,
    Nat.mul_le_mul_left (2^(marked h r)) bp]

theorem split_room (h r : ℕ) : 2*marked h r*(budget h r-marked h r)≤Fintype.card (space_group h r) := by
  have aux (m : ℕ) : 2*m≤2^m := by
    induction m with
    | zero => decide
    | succ m ih =>
      by_cases z : m=0
      · subst m;decide
      · rw [pow_succ];omega
  rw [parent_card]
  exact Nat.mul_le_mul (aux _) (Nat.sub_le ..)

theorem marked_grows (h : ℕ) : Tendsto (marked h) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun k : ℕ => 2^k) _ (tendsto_pow_atTop_atTop_of_one_lt (by decide))
  intro k
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem budget_grows (h : ℕ) : Tendsto (budget h) atTop atTop := by
  apply tendsto_atTop_mono (f:=marked h) _ (marked_grows h)
  intro k;unfold budget
  exact Nat.le_mul_of_pos_left _ (by positivity)

end Green51SharpMixedMenus

#print axioms Green51SharpMixedMenus.levels
#print axioms Green51SharpMixedMenus.marked
#print axioms Green51SharpMixedMenus.budget
#print axioms Green51SharpMixedMenus.space_group
#print axioms Green51SharpMixedMenus.menu
#print axioms Green51SharpMixedMenus.parent_card
#print axioms Green51SharpMixedMenus.index_size
#print axioms Green51SharpMixedMenus.marked_positive
#print axioms Green51SharpMixedMenus.size_relation
#print axioms Green51SharpMixedMenus.sample_room
#print axioms Green51SharpMixedMenus.split_room
#print axioms Green51SharpMixedMenus.marked_grows
#print axioms Green51SharpMixedMenus.budget_grows
