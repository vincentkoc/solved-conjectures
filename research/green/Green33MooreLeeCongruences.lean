import Green33MooreLeeGeometry
import Green33MooreFiniteCertificate

/-! Coefficient congruences with all diagonal corrections retained. -/
namespace Green33FiniteMoore
open Finset Green33Multiplicity Green33ReflectionRigidity Green33FifthDeficit
open Green33TopOrders Green33EvenOrderDefect Green33DilatedProfile Green33CrossDilation
open scoped Classical
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def bit (D : Finset G) (z : G) : ℤ := if z∈D then 1 else 0

omit [AddCommGroup G] in
theorem bit_mass [Fintype G] (D : Finset G) : (∑ z:G,bit D z)=D.card := by
  simp [bit]

theorem triple_law (D : Finset G) (prof : exact D)
    (inj : Function.Injective (fun x:G=>3 • x)) (z:G) :
    (dilated D z:ℤ) ≡ 2*D.card + ((D.card:ℤ)-1)*bit D z -
      bit (D.image (fun x=>3 • x)) z [ZMOD 3] := by
  let T := D.image (fun x=>3 • x)
  have fiber : ((D.filter (fun x=>3 • x=z)).card:ℤ) = bit T z := by
    have bound : (D.filter (fun x=>3 • x=z)).card ≤ 1 := card_le_one.mpr fun a ha b hb =>
      inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    by_cases mem : z∈T
    · obtain ⟨a,ha,e⟩ := mem_image.mp mem
      have pos := card_pos.mpr (show (D.filter (fun x=>3 • x=z)).Nonempty from ⟨a,mem_filter.mpr ⟨ha,e⟩⟩)
      simp [bit,mem];omega
    · have em : D.filter (fun x=>3 • x=z)=∅ := filter_eq_empty_iff.mpr (fun a ha e=>mem (mem_image.mpr ⟨a,ha,e⟩))
      simp [em,bit,mem]
  have cub := cube_residue D z
  have bc : (∑ a∈D,if 3 • a=z then (1:ZMod 3) else 0)=(bit T z:ZMod 3) := by
    calc
      _ = ((D.filter (fun x=>3 • x=z)).card:ZMod 3) := by
        simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      _ = _ := by simpa only [Int.cast_natCast] using congrArg (fun n:ℤ=>(n:ZMod 3)) fiber
  have pt (a:G) : (reps D (z-a):ZMod 3)+diagonalReps D (z-a) =
      2 + (if a=z then (D.card:ZMod 3)-1 else 0) := by
    have e := prof (z-a)
    rw [←Nat.cast_add,e]
    by_cases az : a=z
    · simp [az]; ring
    · simp [sub_ne_zero.mpr (Ne.symm az),az]
  have e := sum_congr (s₁:=D) rfl (fun a _=>pt a)
  simp only [sum_add_distrib,cub,bc,sum_const,nsmul_eq_mul,sum_ite_eq'] at e
  apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp
  push_cast
  change _ = _ - (bit T z:ZMod 3)
  have d : (dilated D z:ZMod 3)=∑ a∈D,(diagonalReps D (z-a):ZMod 3) := by simp [dilated]
  rw [d]
  by_cases mem : z∈D <;> simp [bit,mem] at e ⊢ <;> linear_combination e

variable [Fintype G]

theorem fifth_law (D : Finset G) (m : ℕ) (card : D.card=2*m+1)
    (prof : exact D) (two : Function.Bijective (twice:G→G))
    (size : 2*Fintype.card G=D.card^2+1) (z:G) :
    ((slopeCount D fourfold z:ℤ)+(D.filter (fun x=>5 • x=z)).card)%5 =
      residue m (dilated D z) (bit D z) := by
  have coeff := exact_coefficient D 1 two prof z
  dsimp only at coeff
  have sz : 2*(Fintype.card G:ZMod 5)=(D.card:ZMod 5)^2+1 := by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using congrArg (fun n:ℕ=>(n:ZMod 5)) size
  have cm : (D.card:ZMod 5)=2*m+1 := by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using congrArg (fun n:ℕ=>(n:ZMod 5)) card
  rw [cm] at coeff sz
  unfold residue
  apply (ZMod.intCast_eq_intCast_iff' _ _ 5).mp
  push_cast
  by_cases mem : z∈D <;> simp [bit,mem] at coeff ⊢ <;>
    linear_combination coeff + (2*(2*m+1))*sz

#print axioms bit_mass
#print axioms triple_law
#print axioms fifth_law
end Green33FiniteMoore
