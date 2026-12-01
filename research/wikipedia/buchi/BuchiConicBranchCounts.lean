import BuchiDifferenceWindow
import BuchiIntegerConicRun

/-! A conic above a represented square has two points, except above the two branch values. -/

set_option pp.fullNames true

open Finset
namespace Buchi.ConicWindow

variable {p : ℕ} [Fact p.Prime]

theorem fiber_lower {a z : ZMod p} (nz : a ≠ 0) (odd : (2:ZMod p) ≠ 0)
    (rep : ∃ u : (ZMod p)ˣ, (point a u).1 = z) :
    2 ≤ mult (fun u => (point a u).1) z + (if z^2 = -a then 1 else 0) := by
  classical
  obtain ⟨u,hu⟩ := rep
  let S := univ.filter (fun v : (ZMod p)ˣ => (point a v).1 = z)
  have um : u ∈ S := mem_filter.mpr ⟨mem_univ _,hu⟩
  change 2 ≤ S.card + _
  by_cases zero : z^2 = -a
  · rw [if_pos zero]
    have := one_le_card.mpr (show S.Nonempty from ⟨u,um⟩)
    omega
  rw [if_neg zero,add_zero]
  let y := (point a u).2
  have hy : y^2 = z^2+a := by rw [←hu]; exact point_on a u odd
  have yn : y ≠ 0 := by intro eq;rw [eq,zero_pow (by decide : 2≠0)] at hy;exact zero (by linear_combination -hy)
  let P : conic a := ⟨(z,-y),by simpa using hy⟩
  let v := (pointsEquiv a nz odd).symm P
  have ve := (pointsEquiv a nz odd).apply_symm_apply P
  have vx : (point a v).1 = z := congrArg (fun Q : conic a => Q.val.1) ve
  have vy : (point a v).2 = -y := congrArg (fun Q : conic a => Q.val.2) ve
  apply one_lt_card.mpr
  refine ⟨u,um,v,mem_filter.mpr ⟨mem_univ _,vx⟩,?_⟩
  intro eq
  rw [←eq] at vy
  change y = -y at vy
  exact mul_ne_zero odd yn (by linear_combination vy)

theorem branch_row (I : Finset (ZMod p)) (c a : ZMod p) :
    (∑ j ∈ I, if (c-j)^2 = -a then 1 else 0 : ℕ) ≤ 2 := by
  classical
  rw [←sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  let T := univ.filter (fun z : ZMod p => 1*z^2 = -a)
  apply le_trans (b:=T.card) _ (square_fiber univ one_ne_zero (-a))
  apply card_le_card_of_injOn (fun j => c-j)
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp hj).2⟩
  · intro i _ j _ h
    exact sub_right_inj.mp h

theorem incidence_lower {a t : ZMod p} (nz : a ≠ 0) (odd : (2:ZMod p) ≠ 0)
    (I : Finset (ZMod p)) (rep : ∀ i ∈ I, ∀ j ∈ I,
      ∃ u : (ZMod p)ˣ, (point a u).1 = t+i-j) :
    2*I.card^2 ≤ incidence (fun u => (point a u).1) I t + 2*I.card := by
  classical
  have row (i : ZMod p) (hi : i ∈ I) :
      2*I.card ≤ (∑ j ∈ I, mult (fun u => (point a u).1) (t+i-j)) + 2 := by
    have total := sum_le_sum (fun j hj => fiber_lower nz odd (rep i hi j hj))
    rw [sum_add_distrib] at total
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at total
    have br := branch_row I (t+i) a
    omega
  have total := sum_le_sum row
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib] at total
  unfold incidence
  nlinarith only [total]

#print axioms Buchi.ConicWindow.fiber_lower
#print axioms Buchi.ConicWindow.branch_row
#print axioms Buchi.ConicWindow.incidence_lower

end Buchi.ConicWindow
