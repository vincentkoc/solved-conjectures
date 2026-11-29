import Green51FourRelationGap
import Green51AllColourBudgets

/-! # Sharp relation budgets for the density of avoiding sets -/

namespace Green51SecantProjection
open Finset Green53ParityThreshold Green51Nullity Green51CriticalColours
open scoped Classical Pointwise
variable {G:Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem avoiding_set (D:Finset G) (nz:0∉D) (c:ℕ) (budget:D.card+c+2<rank D+2^(c+1)) :
    ∃ A:Finset G, (∀ d∈D,d∉A+A) ∧ Fintype.card G≤2^c*A.card := by
  obtain ⟨l,ok⟩ := separate D nz c budget
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using kernel_density D l ok

theorem complete_bound (n:ℕ) (A:Finset (Coordinates n))
    (avoid:∀ d∈univ.erase (0:Coordinates n),d∉A+A) : A.card≤1 := by
  apply card_le_one.mpr
  intro a ha b hb
  by_contra ne
  have pos : a+b≠0 := fun e => ne (add_right_cancel (e.trans (ZModModule.add_self b).symm))
  exact avoid _ (mem_erase.mpr ⟨pos,mem_univ _⟩) (add_mem_add ha hb)

theorem density_budgets (b c:ℕ) :
    (∀ n (D:Finset (Coordinates n)),0∉D → D.card≤rank D+b →
      ∃ A:Finset (Coordinates n),(∀ d∈D,d∉A+A) ∧ 2^n≤2^c*A.card) ↔ b+c+2<2^(c+1) := by
  constructor
  · intro all
    by_contra! fail
    obtain ⟨size,dim⟩ := punctured (c+1)
    obtain ⟨A,avoid,lo⟩ := all (c+1) (univ.erase (0:Coordinates (c+1))) (notMem_erase _ _) (by omega)
    have small := complete_bound _ A avoid
    have le := Nat.mul_le_mul_left (2^c) small
    rw [mul_one] at le
    have hp : 0<(2:ℕ)^c := by positivity
    rw [pow_succ] at lo
    omega
  · intro h n D nz budget
    simpa only [Coordinates,Fintype.card_fun,Fintype.card_fin,ZMod.card] using
      avoiding_set D nz c (by omega)
end Green51SecantProjection

#print axioms Green51SecantProjection.avoiding_set
#print axioms Green51SecantProjection.complete_bound
#print axioms Green51SecantProjection.density_budgets
