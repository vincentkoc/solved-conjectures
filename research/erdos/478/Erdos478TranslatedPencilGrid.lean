import Erdos478TruncatedDoublingGrid
import Erdos478QuadraticPencilMinor

/-! Translation preserves additive doubling, so a short grid relation eliminates the constant
coefficient even when all three pencil coefficients vary with the prime. -/
namespace Erdos478.QuadraticPencils
open Finset MultiplicativeErasures
open scoped Pointwise Classical
noncomputable section

theorem translated_additive_carrier {G : Type*} [AddCommGroup G] [DecidableEq G] (C : Finset G) (w : G) :
    ∃ A : Finset G,A.card=C.card ∧ (A+A).card≤(C+C).card ∧ ∀ x,x+w∈C → x∈A := by
  let A := C.image (fun z => z-w)
  have cover : A+A⊆(C+C).image (fun z => z-(w+w)) := by
    intro z hz
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨x+y,mem_add.mpr ⟨x,hx,y,hy,rfl⟩,by abel⟩
  refine ⟨A,card_image_of_injective _ (sub_left_injective), (card_le_card cover).trans card_image_le,?_⟩
  intro x hx
  exact mem_image.mpr ⟨x+w,hx,add_sub_cancel_right x w⟩

theorem short_additive_relation {p s K B : ℕ} (sp : 0<s) (C : Finset (ZMod p))
    (small : (C+C).card≤K*C.card) (fit : (s*B+1)^(K^4+1)*(K^2*C.card)<(B+1)^s)
    (x : Fin s → ZMod p) (inside : ∀ i,x i∈C) :
    ∃ a : Fin s → ℤ,a≠0 ∧ (∀ i,(a i).natAbs≤B) ∧ ∑ i,(a i : ZMod p)*x i=0 := by
  let j : Fin s := ⟨0,sp⟩
  have grow := truncated_growth C ⟨x j,inside j⟩ (T:=s*B) small
  obtain ⟨u,v,ne,eq⟩ := grid_collision C x inside (grow.trans_lt fit)
  let a (i : Fin s) : ℤ := (u i).val-(v i).val
  have diff : a≠0 := by
    intro zero
    apply ne
    funext i
    apply Fin.ext
    have h := congrFun zero i
    change ((u i).val:ℤ)-(v i).val=0 at h
    omega
  refine ⟨a,diff,fun i => by dsimp [a];have := (u i).isLt;have := (v i).isLt;omega,?_⟩
  simp only [nsmul_eq_mul] at eq
  simp [a,sub_mul,sum_sub_distrib,eq]

#print axioms translated_additive_carrier
#print axioms short_additive_relation
end
end Erdos478.QuadraticPencils
