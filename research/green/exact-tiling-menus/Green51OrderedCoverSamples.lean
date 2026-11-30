import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # Enumerating ordered versions of a uniform fixed-size sample -/

open scoped Pointwise

open Finset Function
namespace Green51ExactTilingMenus
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def sample_image {b : ℕ} (v : Fin b → V) : Finset V := univ.image v

noncomputable def orderings (b : ℕ) (B : Finset V) : Finset (Fin b → V) :=
  univ.filter fun v => sample_image v=B

theorem image_card {b : ℕ} (v : Fin b → V) : (sample_image v).card=b ↔ Injective v := by
  simpa [sample_image,card_image_iff] using
    (card_image_iff (s:=(univ : Finset (Fin b))) (f:=v))

theorem orderings_count {b : ℕ} (B : Finset V) (sz : B.card=b) : (orderings b B).card=b.factorial := by
  classical
  let e : Fin b ≃ B := Fintype.equivOfCardEq (by simp [sz])
  let make (p : Fin b ≃ B) (j : Fin b) : V := p j
  have range_eq (p : Fin b ≃ B) : sample_image (make p)=B := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (p i).property
    · intro hx
      exact mem_image.mpr ⟨p.symm ⟨x,hx⟩,mem_univ _,by simp [make]⟩
  have inj : Injective make := by
    intro p q he
    ext j
    exact congrFun he j
  have sur : ∀ v∈orderings b B,∃ p : Fin b ≃ B,make p=v := by
    intro v hv
    have eq := (mem_filter.mp hv).2
    have sub (i : Fin b) : v i∈B := eq ▸ mem_image_of_mem v (mem_univ i)
    let f (i : Fin b) : B := ⟨v i,sub i⟩
    have hi := (image_card v).mp (by rw [eq,sz])
    have hf : Bijective f := by
      constructor
      · intro x y h;exact hi (congrArg Subtype.val h)
      · intro x
        obtain ⟨j,_,hj⟩ := mem_image.mp (show x.val∈sample_image v by rw [eq];exact x.property)
        exact ⟨j,Subtype.ext hj⟩
    exact ⟨Equiv.ofBijective f hf,rfl⟩
  have same : (univ.image make)=orderings b B := by
    ext v
    constructor
    · intro hv
      obtain ⟨p,_,rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨mem_univ _,range_eq p⟩
    · intro hv
      obtain ⟨p,hp⟩ := sur v hv
      exact mem_image.mpr ⟨p,mem_univ _,hp⟩
  rw [←same,card_image_of_injective _ inj,card_univ,Fintype.card_equiv e,Fintype.card_fin]

theorem ordered_event {b : ℕ} (F : Finset (Finset V)) (size : ∀ B∈F,B.card=b) :
    (univ.filter (fun v : Fin b → V => sample_image v∈F)).card=F.card*b.factorial := by
  classical
  rw [←sum_card_fiberwise_eq_card_filter (s:=univ) (t:=F) (g:=@sample_image V _ b)]
  apply sum_const_nat
  intro B hb
  exact orderings_count B (size B hb)

end Green51ExactTilingMenus

#print axioms Green51ExactTilingMenus.sample_image
#print axioms Green51ExactTilingMenus.orderings
#print axioms Green51ExactTilingMenus.image_card
#print axioms Green51ExactTilingMenus.orderings_count
#print axioms Green51ExactTilingMenus.ordered_event
