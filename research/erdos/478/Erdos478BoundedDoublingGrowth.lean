import Erdos478DoublingRemainderCover

/-! Count bounded multisets of summands from the translation cover. This
gives polynomial growth at every scale in any abelian group. -/
namespace Erdos478.DoublingErasures
open Finset
open scoped Pointwise BigOperators
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem sumset_by_multiplicities (F : Finset G) (n : ℕ) : (n • F).card≤(n+1)^F.card := by
  classical
  let value (c : F → Fin (n+1)) : G := ∑ y : F,(c y).val • y.val
  have cover : n • F⊆univ.image value := by
    intro a ha
    obtain ⟨f,eq⟩ := mem_nsmul.mp ha
    let fibre (y : F) := univ.filter (fun i => f i=y)
    let c (y : F) : Fin (n+1) := ⟨(fibre y).card,Nat.lt_succ_of_le (by
      simpa only [Fintype.card_fin] using card_le_univ (fibre y))⟩
    refine mem_image.mpr ⟨c,mem_univ _,?_⟩
    rw [←eq,List.sum_ofFn]
    change (∑ y : F,(fibre y).card • y.val)=_
    calc
      _=∑ y : F,∑ i : Fin n,if f i=y then y.val else 0 := by
        apply sum_congr rfl
        intro y _
        simp only [fibre,←sum_filter,sum_const]
      _=_ := by rw [sum_comm];simp
  exact (card_le_card cover).trans (card_image_le.trans_eq (by simp))

theorem doubling_polynomial_growth (A : Finset G) (non : A.Nonempty) {K : ℕ}
    (small : (A+A).card≤K*A.card) (n : ℕ) :
    (n • A).card≤(n+1)^(K^4)*(K^2*A.card) := by
  obtain ⟨F,cap,cover⟩ := difference_remainder_cover A non small
  obtain ⟨a,ha⟩ := non
  have zero : (0:G)∈A-A := mem_sub.mpr ⟨a,ha,a,ha,sub_self _⟩
  have inside : n • A⊆n • A+(A-A) := fun x hx => mem_add.mpr ⟨x,hx,0,zero,add_zero x⟩
  have rem : (A-A).card≤K^2*A.card := by simpa only [one_nsmul] using difference_growth A ⟨a,ha⟩ small 1 1
  calc
    _≤(n • F+(A-A)).card := card_le_card (inside.trans (iterate_remainder_cover _ _ _ cover n))
    _≤(n • F).card*(A-A).card := card_add_le
    _≤_ := Nat.mul_le_mul ((sumset_by_multiplicities F n).trans (Nat.pow_le_pow_right (by omega) cap)) rem

#print axioms sumset_by_multiplicities
#print axioms doubling_polynomial_growth
end
end Erdos478.DoublingErasures
