import Erdos478FactorialQuotientRecovery

/-! # Intersections between independently rescaled factorial windows -/
namespace Erdos478.AnchorQuotients.Anchor
open Finset
open scoped Classical
variable {ℓ v p : ℕ}

def scaled (a : Anchor ℓ v p) (H : ℕ) (c : ZMod p) : Finset (ZMod p) := by
  classical exact (range (H+1)).image fun i => c*(a.s+i).factorial

theorem mem_scaled {a : Anchor ℓ v p} {H : ℕ} {c y : ZMod p} :
    y∈a.scaled H c ↔ ∃ i≤H,c*(a.s+i).factorial=y := by
  classical simp [scaled]

/-- Recovering the two ordered indices bounds the intersection for every choice of multipliers. -/
theorem intersection_of_recovery [Fact p.Prime] {a b : Anchor ℓ v p} {H : ℕ}
    (recover : ∀ i j k l : ℕ, i≤H → j≤H → k≤H → l≤H → i≠j → k≠l →
      (((a.s+j).factorial:ℕ):ZMod p)/(a.s+i).factorial=
      (((b.s+l).factorial:ℕ):ZMod p)/(b.s+k).factorial → a=b ∧ i=k ∧ j=l)
    (va : a.s+H<p) (vb : b.s+H<p) {c e : ZMod p} (hc : c≠0)
    (apart : a≠b ∨ c≠e) : (a.scaled H c ∩ b.scaled H e).card≤1 := by
  classical
  apply card_le_one.mpr
  intro x hx y hy
  by_contra ne
  obtain ⟨i,hi,ix⟩ := mem_scaled.mp (mem_inter.mp hx).1
  obtain ⟨k,hk,kx⟩ := mem_scaled.mp (mem_inter.mp hx).2
  obtain ⟨j,hj,jy⟩ := mem_scaled.mp (mem_inter.mp hy).1
  obtain ⟨l,hl,ly⟩ := mem_scaled.mp (mem_inter.mp hy).2
  let A (n : ℕ) : ZMod p := (a.s+n).factorial
  let B (n : ℕ) : ZMod p := (b.s+n).factorial
  have ij : i≠j := fun h => ne (ix.symm.trans (h ▸ jy))
  have kl : k≠l := fun h => ne (kx.symm.trans (h ▸ ly))
  have first : c*A i=e*B k := ix.trans kx.symm
  have second : c*A j=e*B l := jy.trans ly.symm
  have ai : A i≠0 := factorial_ne_zero (by omega : a.s+i<p)
  have bk : B k≠0 := factorial_ne_zero (by omega : b.s+k<p)
  have rat : A j/A i=B l/B k := by
    apply (div_eq_div_iff ai bk).mpr
    apply mul_left_cancel₀ hc
    calc c*(A j*B k)=(e*B l)*B k := by rw [←mul_assoc,second]
         _=(e*B k)*B l := by ring
         _=c*(B l*A i) := by rw [←first];ring
  obtain ⟨rfl,rfl,_⟩ := recover i j k l hi hj hk hl ij kl rat
  exact apart.elim (fun h => h rfl) (fun h => h (mul_right_cancel₀ ai first))

theorem intersection_of_large [Fact p.Prime] (prime : ℓ.Prime) (hv : 0<v) {Q H : ℕ}
    (q : 0<Q) (h : 0<H) (large : (scale Q H)^2<p)
    {a b : Anchor ℓ v p} (qa : a.q≤Q) (qb : b.q≤Q)
    (va : a.s+H<p) (vb : b.s+H<p) {c e : ZMod p} (hc : c≠0) (apart : a≠b ∨ c≠e) :
    (a.scaled H c ∩ b.scaled H e).card≤1 :=
  intersection_of_recovery (fun _ _ _ _ ia ja kb lb ne ne' =>
    exact_quotient_recovery prime hv q h large qa qb ia ja kb lb va vb ne ne') va vb hc apart

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- Allowing denominator 2 and denominator 4 together already repeats a directed quotient.
The two steps above index 6 and the single step above index 3 have ratio 4 modulo 13. -/
theorem mixed_valuation_obstruction :
    ((Nat.factorial 8):ZMod 13)/(Nat.factorial 6:ZMod 13)=4 ∧ ((Nat.factorial 4):ZMod 13)/(Nat.factorial 3:ZMod 13)=4 := by decide +kernel

#print axioms intersection_of_recovery
#print axioms intersection_of_large
#print axioms mixed_valuation_obstruction
end Erdos478.AnchorQuotients.Anchor
