import CunninghamEmptyLineBound

/-! A nonzero residue is a sum of two products from any sufficiently large subset. -/
namespace CunninghamChain.OffsetIncidence
open Finset
open scoped Classical
noncomputable section

theorem two_products {p : ℕ} [hp : Fact p.Prime] (A : Finset (ZMod p))
    (nz : ∀ a∈A,a≠0) (size : p^3<A.card^4) {t : ZMod p} (ht : t≠0) :
    ∃ a∈A, ∃ b∈A, ∃ c∈A, ∃ d∈A, a*b+c*d=t := by
  classical
  let S := A ×ˢ A
  let line := fun ac : Plane p => (-ac.1/ac.2,t/ac.2)
  let L := S.image line
  have inj : Set.InjOn line (S: Set (Plane p)) := by
    intro ac hac uv huv eq
    obtain ⟨au,cu⟩ := mem_product.mp hac
    obtain ⟨av,cv⟩ := mem_product.mp huv
    have slope := congrArg Prod.fst eq
    have off := congrArg Prod.snd eq
    change -ac.1/ac.2= -uv.1/uv.2 at slope
    change t/ac.2=t/uv.2 at off
    have b1 := nz _ cu
    have b2 := nz _ cv
    have mult := (div_eq_div_iff b1 b2).mp off
    have denom : ac.2=uv.2 := (mul_left_cancel₀ ht mult).symm
    apply Prod.ext _ denom
    rw [denom] at slope
    exact neg_inj.mp ((div_left_inj' b2).mp slope)
  have cnt : L.card=A.card^2 := by rw [card_image_of_injOn inj,card_product,pow_two]
  by_contra! none
  have empty (l : Plane p) (hl : l∈L) : loadAt S l=0 := by
    obtain ⟨ac,mem,rfl⟩ := mem_image.mp hl
    obtain ⟨ha,hc⟩ := mem_product.mp mem
    apply sum_eq_zero
    intro u hu
    obtain ⟨hb,hd⟩ := mem_product.mp hu
    apply if_neg
    intro eq
    change (-ac.1/ac.2)*u.1+t/ac.2=u.2 at eq
    have nc := nz _ hc
    field_simp at eq
    apply none _ ha _ hb _ hc _ hd
    linear_combination -eq
  have bound := empty_line_bound S L empty
  rw [cnt,show S.card=A.card^2 by rw [card_product,pow_two]] at bound
  nlinarith only [size,bound]

#print axioms two_products
end
end CunninghamChain.OffsetIncidence
