import Green33OptimalProfileRows

/-! The elementary abelian (16,6,2) difference set reaches equality while
omitting ten labels (Kibler's entry 8, as listed by Nilson and Cameron). -/
namespace Green33SupportProfile
open Finset
abbrev BinaryFour := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

def binarySix : Finset BinaryFour :=
  {(0,0,0,0),(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,1,1,1)}

theorem binary_rows : binarySix.card=6 ∧ ∀ z:BinaryFour,
    (reflectedRow binarySix z).card=(if z=0 then 6 else 2) := by decide +kernel

theorem binary_equality :
    ∃ w:BinaryFour→ℝ, (∀ x,0≤w x) ∧ (∀ x∉binarySix,w x=0) ∧
      (∀ z,2≤row w z) ∧ (binarySix.card:ℝ)*((Fintype.card BinaryFour:ℝ)-1)*2=
        ((binarySix.card:ℝ)-1)*(∑ x,w x)^2 := by
  let w (x:BinaryFour):ℝ:=if x∈binarySix then 1 else 0
  have inside (x) (h:x∈binarySix) : w x=1 := by simp [w,h]
  have outside (x) (h:x∉binarySix) : w x=0 := by simp [w,h]
  have mass : (∑ x,w x)=6 := by simp [w,binary_rows.1]
  refine ⟨w,fun x=>by dsimp [w];split <;> norm_num,outside,fun z=>?_,?_⟩
  · rw [uniform_row_count binarySix w 1 inside outside z,binary_rows.2]
    split <;> norm_num
  · rw [binary_rows.1,mass]
    norm_num [BinaryFour,Fintype.card_prod,ZMod.card]

#print axioms binary_rows
#print axioms binary_equality
end Green33SupportProfile
