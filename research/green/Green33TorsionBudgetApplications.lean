import Green33AbelianTorsionObstruction
import Green33BinaryQuotientSurplus
import Green33LeeParityWeights

/-! The ordinary-basis obstruction as an inequality for groups that
admit a specified number of independent binary checks. -/
namespace Green33TorsionDeficit
open Finset
open scoped Classical Pointwise

theorem binary_basis_budget :
    ∃ C:ℕ,∀ H r:ℕ,∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A:Finset G),
      A+A=univ → A.card^2≤2*Fintype.card G+H →
      ∀ P:G→+(Fin r→ZMod 2),Function.Surjective P → 2*2^r≤C*(H+1)^2 := by
  obtain ⟨C,law⟩:=all_torsion_budgets
  refine ⟨C,fun H r G _ _ _ A full budget P onto=>?_⟩
  have div:=binary_quotient_dvd P onto (fun x=>by
    ext i;change x i+x i=0;rw [←two_mul,show (2:ZMod 2)=0 by decide,zero_mul])
  have ne:Nonempty {x:G // x+x=0}:=⟨0,zero_add _⟩
  have bound:=Nat.le_of_dvd (Nat.card_pos (α:={x:G // x+x=0})) div
  have lower:2^r≤(twoTorsion G).card:=by
    simpa [twoTorsion,Nat.card_eq_fintype_card,Fintype.card_pi,Fintype.card_subtype] using bound
  exact (Nat.mul_le_mul_left 2 lower).trans (law H G A full budget)

#print axioms binary_basis_budget
end Green33TorsionDeficit
