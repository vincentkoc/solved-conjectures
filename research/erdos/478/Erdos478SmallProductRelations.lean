import Erdos478PowerGridScale
import Erdos478SeparatedWordObstruction

/-! A multiplicatively small-doubling set containing sufficiently many
endpoints forces a bounded nonzero relation among their powers. -/
namespace Erdos478.MultiplicativeErasures
open Finset DoublingErasures
open scoped Pointwise
noncomputable section
variable {G : Type*} [CommGroup G] [DecidableEq G]

omit [DecidableEq G] in
theorem relation_of_two_words {s B : ℕ} (x : Fin s → G) (u v : Fin s → Fin (B+1)) (diff : u≠v)
    (eq : (∏ i,(x i)^(u i).val)=∏ i,(x i)^(v i).val) :
    ∃ a : Fin s → ℤ,a≠0 ∧ (∀ i,(a i).natAbs≤B) ∧ WordRelation a x := by
  let a (i : Fin s) : ℤ := (u i).val-(v i).val
  have ne : a≠0 := by
    intro zero
    apply diff
    funext i
    apply Fin.ext
    have h := congrFun zero i
    change ((u i).val:ℤ)-(v i).val=0 at h
    omega
  refine ⟨a,ne,fun i => by dsimp [a];have := (u i).isLt;have := (v i).isLt;omega,?_⟩
  let m (i : Fin s) := min (u i).val (v i).val
  have pos (i) : (u i).val=posPart a i+m i := by dsimp [posPart,a,m];omega
  have neg (i) : (v i).val=negPart a i+m i := by dsimp [negPart,a,m];omega
  simp only [pos,neg,pow_add,prod_mul_distrib,mul_left_inj] at eq
  exact eq

theorem relation_in_product_carrier {K m p B : ℕ} (bp : 0<B) (root : p≤B^(wordDimension K m+2))
    (high : wordConstant K m^(m+1)≤B) (C : Finset G) (small : (C*C).card≤K*C.card)
    (size : C.card^(m+1)≤p^m) (x : Fin (wordDimension K m) → G) (inside : ∀ i,x i∈C) :
    ∃ a : Fin (wordDimension K m) → ℤ,a≠0 ∧ (∀ i,(a i).natAbs≤B) ∧ WordRelation a x := by
  let A : Finset (Additive G) := C
  let y (i : Fin (wordDimension K m)) := Additive.ofMul (x i)
  have inc (i) : y i∈A := inside i
  let j : Fin (wordDimension K m) := ⟨0,by unfold wordDimension;omega⟩
  have grow := truncated_growth A ⟨_,inc j⟩ (K:=K) (T:=wordDimension K m*B) small
  obtain ⟨u,v,ne,eq⟩ := grid_collision A y inc (grow.trans_lt (word_scale_fits bp root high size))
  apply relation_of_two_words x u v ne
  simpa only [toMul_sum,toMul_nsmul,toMul_ofMul,y] using congrArg Additive.toMul eq

#print axioms relation_of_two_words
#print axioms relation_in_product_carrier
end
end Erdos478.MultiplicativeErasures
