import Green100DifferenceLabels

/-! The squared difference-label counts are the ordinary additive energy
of the graph, with the additive structure on both coordinates. -/

open Finset Green100DifferenceLabels Green100CyclicTranslationDefects
open scoped Pointwise

namespace Green100GraphDifferenceEnergy

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def graph (f : ZMod n ≃ G) : Finset (ZMod n × G) :=
  univ.image (fun x => (x,f x))

omit [AddCommGroup G] [Fintype G] in
@[simp] theorem mem_graph (f : ZMod n ≃ G) (u : ZMod n × G) :
    u∈graph f ↔ u.2=f u.1 := by
  rcases u with ⟨x,y⟩
  simp [graph,eq_comm]

omit [AddCommGroup G] [Fintype G] in
@[simp] theorem graph_card (f : ZMod n ≃ G) : (graph f).card=n := by
  rw [graph,card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e),card_univ,ZMod.card]

theorem reflect_energy {A : Type*} [AddCommGroup A] [DecidableEq A] (s : Finset A) :
    s.addEnergy (-s)=s.addEnergy s := by
  classical
  let e : (A×A)×A×A ≃ (A×A)×A×A :=
    (Equiv.refl _).prodCongr ((Equiv.prodComm A A).trans ((Equiv.neg A).prodCongr (Equiv.neg A)))
  apply card_equiv e
  rintro ⟨⟨a,b⟩,c,d⟩
  change (((a,b),(c,d)) ∈ ((s ×ˢ s) ×ˢ (-s) ×ˢ (-s)).filter _ ↔
    ((a,b),(-d,-c)) ∈ ((s ×ˢ s) ×ˢ s ×ˢ s).filter _)
  simp only [mem_filter,mem_product,mem_neg']
  have eqv : a+c=b+d ↔ a+ -d=b+ -c := by
    constructor <;> intro h <;> apply sub_eq_zero.mp <;> rw [← sub_eq_zero] at h <;>
      convert h using 1 <;> abel
  rw [eqv]
  tauto

omit [Fintype G] in
theorem multiplicity (f : ZMod n ≃ G) (h y : ZMod n) :
    (((graph f) ×ˢ (-(graph f))).filter fun uv => uv.1+uv.2=(h,f y)).card =
      (fibre (label f h) y).card := by
  apply card_nbij' (fun p => -p.2.1) (fun x => ((x+h,f (x+h)),(-x,-f x)))
  · rintro ⟨⟨u,v⟩,x,z⟩ hp
    simp only [Finset.mem_coe,mem_filter,mem_product,mem_neg',mem_graph,Prod.fst_neg,Prod.snd_neg,
      Prod.mk.injEq,Prod.mk_add_mk] at hp
    rcases hp with ⟨⟨hv,hz⟩,hu,hw⟩
    have he : -x+h=u := by rw [← hu]; abel
    refine Finset.mem_filter.mpr ⟨mem_univ _,?_⟩
    change f.symm (f (-x+h)-f (-x))=y
    rw [he]
    apply f.injective
    rw [Equiv.apply_symm_apply,← hv,← hz,← hw]
    abel
  · intro x hx
    have hl := (mem_filter.mp hx).2
    change f.symm (f (x+h)-f x)=y at hl
    have ee := congrArg f hl
    rw [Equiv.apply_symm_apply] at ee
    simp [ee,← sub_eq_add_neg]
  · rintro ⟨⟨u,v⟩,x,z⟩ hp
    simp only [Finset.mem_coe,mem_filter,mem_product,mem_neg',mem_graph,Prod.fst_neg,Prod.snd_neg,
      Prod.mk.injEq,Prod.mk_add_mk] at hp
    rcases hp with ⟨⟨hv,hz⟩,hu,hw⟩
    have he : -x+h=u := by rw [← hu]; abel
    simp [he,hv,← hz]
  · intro x _
    simp

theorem energy (f : ZMod n ≃ G) :
    (graph f).addEnergy (graph f)=∑ h,∑ y,(fibre (label f h) y).card^2 := by
  rw [← reflect_energy (graph f),addEnergy_eq_sum_sq,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro h _
  rw [← Equiv.sum_comp f]
  simp only [multiplicity]

end Green100GraphDifferenceEnergy
