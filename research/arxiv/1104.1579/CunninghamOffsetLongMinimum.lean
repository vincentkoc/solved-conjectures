import CunninghamOffsetBlockBounds
import CunninghamOffsetMinimizer

/-! A full period makes the least shifted valuation explicit. -/
namespace CunninghamChain.ShiftedDivisor
open PairedFixedDivisor

theorem product_valuation {q h k x : ℕ} (xp : 0<x) :
    (paired h k x).factorization q=(branch true k (x+h)).factorization q+
      (branch false k x).factorization q := by
  rw [paired,Nat.factorization_mul (branch_pos true k (by omega : 0<x+h)).ne'
    (branch_pos false k xp).ne',Finsupp.add_apply]

theorem coordinate_sum (q x h : ℕ) :
    coordinate (m:=q) true (x+h)+coordinate false x=(h:ZMod q)+2 := by
  simp only [coordinate,if_true,Bool.false_eq_true,if_false,Nat.cast_add];ring

theorem long_minimum {q j k : ℕ} (pr : q.Prime) (odd : 2<q)
    (full : orderOf (2:ZMod q)=q-1) (small : j<orderOf (2:ZMod q)) (large : q-1≤k)
    {h : ℕ} (phase : (h:ZMod q)+2=2^j*2) :
    (∃ x : ℕ, 0<x ∧ (x:ZMod q)=1 ∧ (paired h k x).factorization q=exponent (j+k) q) ∧
    ∀ x>0,exponent (j+k) q≤(paired h k x).factorization q := by
  refine ⟨shifted_minimizer pr odd full small k h phase,?_⟩
  intro x xp
  rw [product_valuation xp]
  have eq := (coordinate_sum q x h).trans phase
  have xhp : 0<x+h := by omega
  by_cases inactive : coordinate (m:=q) true (x+h)=0
  · rw [inactive,zero_add] at eq
    exact (phase_lower_bound pr odd xp small false eq).trans (Nat.le_add_left ..)
  by_cases other : coordinate (m:=q) false x=0
  · rw [other,add_zero] at eq
    exact (phase_lower_bound pr odd xhp small true eq).trans (Nat.le_add_right ..)
  have base {z : ℕ} (zp : 0<z) (b : Bool) (active : coordinate (m:=q) b z≠0) :
      exponent k q≤(branch b k z).factorization q := by
    obtain ⟨i,hi,e⟩ := primitive_phase pr odd full active
    exact (exponent_monotone q (Nat.le_add_left k i)).trans (phase_lower_bound pr odd zp hi b e)
  have cost := exponent_two_branches pr odd large (full ▸ small)
  have both := Nat.add_le_add (base xhp true inactive) (base xp false other)
  omega

#print axioms long_minimum
end CunninghamChain.ShiftedDivisor
