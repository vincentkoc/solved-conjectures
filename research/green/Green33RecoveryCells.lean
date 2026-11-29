import Green33RecoveryMatching
/-! Complete cyclic fibres with exactly as many pair slots as outputs. -/
open Finset
open scoped BigOperators
namespace Green33LiftRecovery
variable {V C H : Type*} [DecidableEq V] [Fintype C] [AddCommGroup C] [DecidableEq C]
  [Fintype H] [AddCommGroup H] [DecidableEq H]

def fibre (π : H →+ C) (c : C) := univ.filter fun h => π h=c

omit [Fintype C] in
theorem fibre_size (π : H →+ C) (onto : Function.Surjective π) (c : C) :
    (fibre π c).card=Fintype.card π.ker := by
  classical
  obtain ⟨w,hw⟩ := onto c
  have eq : (univ : Finset π.ker).image (fun u : π.ker => w+(u:H))=fibre π c := by
    ext y
    constructor
    · intro hy
      obtain ⟨u,_,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_univ _,by simp [hw,AddMonoidHom.mem_ker.mp u.property]⟩
    · intro hy
      refine mem_image.mpr ⟨⟨y-w,by simp [AddMonoidHom.mem_ker,(mem_filter.mp hy).2,hw]⟩,mem_univ _,?_⟩
      change w+(y-w)=y
      abel
  rw [←eq,card_image_of_injective _ (fun u v h => Subtype.ext (add_left_cancel h)),card_univ]

def outputs (B : Finset V) (x : V → H) := (B.powersetCard 2).image fun p => ∑ a ∈ p,x a

def fullRows (π : H →+ C) (B : Finset V) (x : V → H) := ((outputs B x)ᶜ.image π)ᶜ

def regularRows (π : H →+ C) (B : Finset V) (x : V → H) :=
  (fullRows π B x).filter fun c => (pairs B (π ∘ x) c).card=Fintype.card π.ker

omit [DecidableEq V] in
theorem missing_rows (π : H →+ C) (B : Finset V) (x : V → H) :
    (fullRows π B x)ᶜ.card ≤ (outputs B x)ᶜ.card := by
  simpa [fullRows] using (card_image_le (s:=(outputs B x)ᶜ) (f:=π))

omit [DecidableEq V] in
theorem full_image {π : H →+ C} {B : Finset V} {x : V → H} {c : C} (ok : c∈fullRows π B x) :
    (pairs B (π ∘ x) c).image (fun p => ∑ a ∈ p,x a) = fibre π c := by
  ext h
  constructor
  · intro hit
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hit
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [map_sum,Function.comp_apply] using (mem_filter.mp hp).2⟩
  · intro hf
    have ph := (mem_filter.mp hf).2
    have cov : h∈outputs B x := by
      by_contra miss
      exact mem_compl.mp ok (ph ▸ mem_image_of_mem π (mem_compl.mpr miss))
    obtain ⟨p,hp,eq⟩ := mem_image.mp cov
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,by simpa only [Function.comp_apply,←map_sum,eq] using ph⟩,eq⟩

omit [DecidableEq V] in
theorem regular_budget (π : H →+ C) (onto : Function.Surjective π) (B : Finset V) (x : V → H) :
    (regularRows π B x)ᶜ.card + Fintype.card π.ker*Fintype.card C ≤
      B.card.choose 2 + (Fintype.card π.ker+1)*(outputs B x)ᶜ.card := by
  classical
  let K := Fintype.card π.ker
  let F := fullRows π B x
  let R := regularRows π B x
  let n (c:C) := (pairs B (π ∘ x) c).card
  have low (c:C) (hc:c∈F) : K≤n c := by
    rw [show K=(fibre π c).card from (fibre_size _ onto c).symm,←full_image hc]; exact card_image_le
  have cap : K*F.card + (F.filter fun c => n c≠K).card ≤ B.card.choose 2 := by
    have total : ∑ c,n c=B.card.choose 2 := by
      simpa [n,pairs] using sum_card_fiberwise_eq_card_filter (B.powersetCard 2) (univ : Finset C) (fun p => ∑ a ∈ p,(π ∘ x) a)
    rw [←total]
    apply le_trans _ (sum_le_univ_sum_of_nonneg (s:=F) fun c => Nat.zero_le (n c))
    rw [card_filter,show K*F.card=∑ _ ∈ F,K by simp [Nat.mul_comm],←sum_add_distrib]
    apply sum_le_sum
    intro c hc
    have := low c hc
    split <;> omega
  have part := card_filter_add_card_filter_not (s:=F) (p:=fun c => n c=K)
  change R.card+(F.filter fun c => n c≠K).card=F.card at part
  have rc := card_add_card_compl R
  have fc := card_add_card_compl F
  have eq : K*F.card+K*Fᶜ.card=K*Fintype.card C := by rw [←Nat.mul_add,fc]
  have holes := missing_rows π B x
  change Fᶜ.card ≤ _ at holes
  change Rᶜ.card+K*_≤_+(K+1)*_
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left (K+1) holes) _)
  rw [Nat.add_mul,one_mul]
  omega
#print axioms regular_budget
#print axioms full_image
end Green33LiftRecovery
