import Green33TorsionDeficitCount
import Green33AbelianBoundedDefect

/-! In all finite abelian groups, bounded additive deficit bounds the
order of the full subgroup killed by two. -/
namespace Green33TorsionDeficit
open Finset Green33ReflectionRigidity Green33AbelianDefect
open scoped Pointwise Classical

theorem reflected_budget {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A:Finset G) (c:G) (stable:reflectedPart A c=A) (full:A+A=univ)
    (H:ℕ) (budget:A.card^2≤2*Fintype.card G+H) :
    2*(twoTorsion G).card≤H^2+3*H+4 := by
  let m:=(fixed A c).card
  have f:=fixed_budget A c stable full
  have mcap:m≤H+2:=by dsimp [m];omega
  have first:=Nat.mul_le_mul_left m mcap
  have second:=Nat.mul_le_mul_right H mcap
  have total:=reflected_torsion A c stable full
  change 2*Fintype.card G+2*(twoTorsion G).card+2*m≤A.card^2+m^2+4 at total
  nlinarith only [budget,first,second,total]

theorem large_torsion_budget :
    ∃ R:ℕ,∀ H:ℕ,∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A:Finset G),
      max R (4*H+1)≤A.card → A+A=univ → A.card^2≤2*Fintype.card G+H →
        2*(twoTorsion G).card≤H^2+3*H+4 := by
  obtain ⟨R,cut⟩:=reflection_uniform
  refine ⟨R,fun H G _ _ _ A late full budget=>?_⟩
  obtain ⟨c,stable⟩:=cut H G A late full budget
  exact reflected_budget A c stable full H budget

/-- A single constant works simultaneously for every deficit and size,
including bases below the reflection threshold. -/
theorem all_torsion_budgets :
    ∃ C:ℕ,∀ H:ℕ,∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A:Finset G),
      A+A=univ → A.card^2≤2*Fintype.card G+H → 2*(twoTorsion G).card≤C*(H+1)^2 := by
  obtain ⟨R,cut⟩:=large_torsion_budget
  refine ⟨(R+4)^2+4,fun H G _ _ _ A full budget=>?_⟩
  by_cases big:max R (4*H+1)≤A.card
  · have main:=cut H G A big full budget
    have z:=Nat.zero_le ((R+4)^2*(H+1)^2)
    nlinarith only [main,z,Nat.zero_le H,Nat.zero_le (H^2)]
  have small:A.card≤(R+4)*(H+1):=by
    have a:R≤(R+4)*(H+1):=by nlinarith only [Nat.zero_le (R*H),Nat.zero_le H]
    have b:4*H+1≤(R+4)*(H+1):=by nlinarith only [Nat.zero_le (R*H),Nat.zero_le R]
    exact (not_le.mp big).le.trans (max_le a b)
  have group:=order_bound A full
  have count:(twoTorsion G).card≤Fintype.card G:=card_le_univ _
  have square:=Nat.pow_le_pow_left small 2
  rw [mul_pow] at square
  nlinarith only [group,count,square,Nat.zero_le H,Nat.zero_le (H^2)]

#print axioms reflected_budget
#print axioms large_torsion_budget
#print axioms all_torsion_budgets
end Green33TorsionDeficit
