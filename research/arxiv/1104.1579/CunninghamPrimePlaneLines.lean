import Mathlib

/-! Point and pair counts for the nonvertical lines of a finite prime plane. -/
namespace CunninghamChain.OffsetIncidence
open Finset
open scoped Classical
noncomputable section

abbrev Plane (p : ℕ) := ZMod p × ZMod p
def hit {p : ℕ} (u l : Plane p) : ℕ := if l.1*u.1+l.2=u.2 then 1 else 0

theorem through_point {p : ℕ} [Fact p.Prime] (u : Plane p) : ∑ l,hit u l=p := by
  have eq (m c : ZMod p) : m*u.1+c=u.2 ↔ c=u.2-m*u.1 := by
    constructor <;> intro h <;> linear_combination h
  change (∑ l : ZMod p × ZMod p,hit u l)=p
  rw [Fintype.sum_prod_type]
  simp [hit,eq,ZMod.card]

theorem common_line_unique {p : ℕ} [Fact p.Prime] {u v l r : Plane p} (ne : u≠v)
    (lu : l.1*u.1+l.2=u.2) (lv : l.1*v.1+l.2=v.2)
    (ru : r.1*u.1+r.2=u.2) (rv : r.1*v.1+r.2=v.2) : l=r := by
  have dx : u.1-v.1≠0 := by
    intro h
    apply ne
    have first := sub_eq_zero.mp h
    exact Prod.ext first (by rw [←lu,←lv,first])
  have prod : (l.1-r.1)*(u.1-v.1)=0 := by linear_combination lu-lv-ru+rv
  have one := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right dx)
  exact Prod.ext one (by rw [one] at lu;linear_combination lu-ru)

theorem through_pair {p : ℕ} [Fact p.Prime] (u v : Plane p) :
    ∑ l,hit u l*hit v l ≤ (if u=v then p else 0)+1 := by
  classical
  by_cases e : u=v
  · subst v
    have same (l : Plane p) : hit u l*hit u l=hit u l := by unfold hit;split <;> decide
    simp [same,through_point]
  · let lines := univ.filter fun l : Plane p => l.1*u.1+l.2=u.2 ∧ l.1*v.1+l.2=v.2
    have bound : lines.card≤1 := by
      apply card_le_one.mpr
      intro l hl r hr
      exact common_line_unique e (mem_filter.mp hl).2.1 (mem_filter.mp hl).2.2
        (mem_filter.mp hr).2.1 (mem_filter.mp hr).2.2
    have sum : (∑ l,hit u l*hit v l)=lines.card := by
      rw [show lines.card=∑ l : Plane p, if l.1*u.1+l.2=u.2 ∧ l.1*v.1+l.2=v.2 then 1 else 0 by
        simp only [lines,card_filter]]
      apply sum_congr rfl
      intro l _
      by_cases a : l.1*u.1+l.2=u.2 <;> by_cases b : l.1*v.1+l.2=v.2 <;> simp [hit,a,b]
    simpa [e,sum] using bound

#print axioms through_point
#print axioms through_pair
end
end CunninghamChain.OffsetIncidence
