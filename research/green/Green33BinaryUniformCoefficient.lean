import Green33EvenOrderMaskProfile
import Green33BinaryPopulationMass

/-! The doubled group sum has one coefficient per binary coset, namely
the coset's basis population multiplied by the size of the doubling kernel. -/
namespace Green33EvenOrderDefect
open Finset Green33FifthDeficit Green33CrossDilation Green33SparseReflection Green33TorsionDeficit
open scoped Classical
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem uniform_coefficient (D:Finset G) (z:G):
    (mask 5 D*weight (univ:Finset G) twice).coeff z=
      (((twoTorsion G).card*(cell D (projection G) (projection G z)).card:ℕ):ZMod 5):=by
  rw [product_weight_coeff]
  congr 1
  have each (a:G):(∑ b:G,if a+twice b=z then 1 else 0)=
      if projection G a=projection G z then (twoTorsion G).card else 0:=by
    have test (b:G):a+twice b=z ↔ doubling G b=z-a:=by
      change a+(b+b)=z ↔ b+b=z-a
      rw [eq_sub_iff_add_eq,add_comm a]
    simp_rw [test]
    rw [←card_filter]
    have h:=doubling_fiber_count (z-a)
    simp only [map_sub,sub_eq_zero] at h
    by_cases eq:projection G a=projection G z
    · simpa only [groupFiber,if_pos eq,if_pos eq.symm] using h
    · simpa only [groupFiber,if_neg eq,if_neg (Ne.symm eq)] using h
  simp only [card_filter,sum_product,each,cell]
  rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
  congr 1
  rw [card_filter]

#print axioms uniform_coefficient
end Green33EvenOrderDefect
