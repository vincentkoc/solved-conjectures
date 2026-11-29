import Green33MooreSingularFifth
import Green33MooreExactProfile

/-! Separation of the first three dilations at exact Lee sphere order. -/
namespace Green33FiniteMoore
open Finset Green33Multiplicity Green33ReflectionRigidity Green33FifthDeficit
open Green33TopOrders Green33EvenOrderDefect Green33DilatedProfile Green33CrossDilation
open scoped Classical
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def exact (D : Finset G) : Prop := ∀ z : G,
  reps D z + diagonalReps D z = if z=0 then D.card+1 else 2

theorem double_unique {D : Finset G} (h : exact D) (two : Function.Injective (twice : G → G))
    {a x y : G} (ha : a∈D) (nz : a≠0) (hx : x∈D) (hy : y∈D)
    (eq : x+y=twice a) : x=a := by
  have nonzero : twice a ≠ 0 := fun e => nz (two (e.trans (show twice (0:G)=0 by simp [twice]).symm))
  have pos : 0 < diagonalReps D (twice a) := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  have p := h (twice a)
  rw [if_neg nonzero] at p
  have le : reps D (twice a) ≤ 1 := by omega
  have pair := card_le_one.mp le (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,eq⟩)
      (a,a) (mem_filter.mpr ⟨mem_product.mpr ⟨ha,ha⟩,rfl⟩)
  exact congrArg Prod.fst pair

theorem double_separate {D : Finset G} (h : exact D) (two : Function.Injective (twice : G → G))
    (zero : (0:G)∈D) {a : G} (ha : a∈D) (dbl : twice a∈D) : a=0 := by
  by_contra nz
  exact nz (double_unique h two ha nz zero dbl (zero_add _)).symm

theorem triple_separate {D : Finset G} (h : exact D) (two : Function.Injective (twice : G → G))
    (st : reflectedPart D 0=D) {a : G} (ha : a∈D) (tr : 3 • a∈D) : a=0 := by
  by_contra nz
  have neg : -a∈D := (show -a∈D ↔ a∈D by simpa only [st,zero_sub] using reflect_mem_iff D 0 a).mpr ha
  have e : -a=a := double_unique h two ha nz neg tr (by dsimp [twice]; abel)
  apply nz
  apply two
  change a+a=0+0
  calc a+a = -a+a := congrArg (·+a) e.symm
       _ = 0+0 := by simp

theorem diagonal_double_product {D : Finset G} (h : exact D)
    (two : Function.Injective (twice : G → G)) (zero : (0:G)∈D)
    {z : G} (nz : z≠0) : diagonalReps D z * diagonalReps D (twice z) = 0 := by
  by_contra ne
  have a : 0<diagonalReps D z := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at ne
  have b : 0<diagonalReps D (twice z) := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at ne
  obtain ⟨x,hx⟩ := card_pos.mp a
  obtain ⟨y,hy⟩ := card_pos.mp b
  obtain ⟨xd,ex⟩ := mem_filter.mp hx
  obtain ⟨yd,ey⟩ := mem_filter.mp hy
  have yz : y=z := two ey
  have zx : twice x=z := ex
  have x0 := double_separate h two zero xd (show twice x∈D from zx.symm ▸ yz ▸ yd)
  apply nz
  simpa [x0,twice] using zx.symm

theorem dilated_zero {D : Finset G} (h : exact D) (st : reflectedPart D 0=D)
    (two : Function.Injective (twice : G → G)) (zero : (0:G)∈D) :
    dilated D 0=1 := by
  rw [←double_count, slope_inputs]
  have eq : D.filter (fun b => (0:G)-twice b∈D) = {0} := by
    ext a
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨ha,hb⟩
      have iff := reflect_mem_iff D 0 (twice a)
      rw [st] at iff
      exact double_separate h two zero ha (iff.mp hb)
    · rintro rfl
      simpa [twice] using And.intro zero zero
  rw [eq,card_singleton]

#print axioms double_unique
#print axioms double_separate
#print axioms triple_separate
#print axioms diagonal_double_product
#print axioms dilated_zero
end Green33FiniteMoore
