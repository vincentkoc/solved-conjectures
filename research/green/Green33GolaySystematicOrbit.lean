import Green33GolayNormalizedColumns

/-! Changes of coordinates for systematic ternary syndrome sets. -/
namespace Green33GolayAffine
open Finset
open scoped Pointwise

theorem image_rigid {B : Finset V} (h : Rigid B) (e : V ≃+ V) : Rigid (B.image e) := by
  intro a ha b hb c hc d hd nz eq
  obtain ⟨aa,inA,rfl⟩ := mem_image.mp ha
  obtain ⟨bb,inB,rfl⟩ := mem_image.mp hb
  obtain ⟨cc,inC,rfl⟩ := mem_image.mp hc
  obtain ⟨dd,inD,rfl⟩ := mem_image.mp hd
  rw [←map_add] at nz
  rw [←map_add,←map_add] at eq
  exact (h aa inA bb inB cc inC dd inD (fun z=>nz (z ▸ map_zero e)) (e.injective eq)).imp
    (congrArg e) (congrArg e)

theorem image_neg {B : Finset V} (h : ∀ x∈B,-x∈B) (e : V ≃+ V) :
    ∀ x∈B.image e,-x∈B.image e := by
  intro _ hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨-a,h a ha,map_neg e a⟩

private def scale (v : V) (inv : ∀ i,v i*v i=1) : V ≃+ V where
  toFun x i := v i*x i
  invFun x i := v i*x i
  left_inv x := by funext i; change v i*(v i*x i)=_; rw [←mul_assoc,inv,one_mul]
  right_inv x := by funext i; change v i*(v i*x i)=_; rw [←mul_assoc,inv,one_mul]
  map_add' a b := by funext i; exact mul_add _ _ _

private theorem scaled_unit (v : V) (inv : ∀ i,v i*v i=1) (u : V) (hu : u∈units) :
    scale v inv u∈units := by
  have all : ∀ v:V,(∀ i,v i*v i=1) → ∀ u∈units,(fun i=>v i*u i)∈units := by decide +kernel
  exact all v inv u hu

theorem systematic_orbit {B : Finset V} (h : Systematic B) :
    ∃ e : V ≃+ V, B.image e=vectors representative := by
  obtain ⟨v,hv⟩ := (slots_bijective h).2 (5,true)
  have inv := full_slot v.val (congrArg Prod.fst hv)
  let e := scale v.val inv
  have invol (x : V) : e (e x)=x := e.left_inv x
  have all : Systematic (B.image e) := {
    size := (card_image_of_injective _ e.injective).trans h.size
    base := fun u hu=>mem_image.mpr ⟨e u,h.base (scaled_unit v.val inv u hu),invol u⟩
    neg := image_neg h.neg e
    rigid := image_rigid h.rigid e }
  have one : (1:V)∈B.image e := mem_image.mpr ⟨v.val,(mem_sdiff.mp v.property).1,funext inv⟩
  obtain ⟨f,hf⟩ := normalized_shape all one
  refine ⟨e.trans f,?_⟩
  simpa only [image_image,AddEquiv.coe_trans,Function.comp_def] using hf

/-- A covering set spans, so a choice of five of its vectors gives the
systematic coordinates. Only the negation symmetry and sum rigidity are used
once those coordinates have been chosen. -/
theorem basis_coordinates (B : Finset V) (full : B+B=univ)
    (neg : ∀ x∈B,-x∈B) : ∃ e : V ≃+ V,units⊆B.image e := by
  classical
  have sp : Submodule.span (ZMod 3) (B:Set V)=⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp (show x∈B+B by rw [full];exact mem_univ _)
    exact eq ▸ Submodule.add_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  obtain ⟨T,sub,spT,ind⟩ := exists_linearIndependent (ZMod 3) (B:Set V)
  let b : Module.Basis T (ZMod 3) V := Module.Basis.mk ind (by
    rw [Subtype.range_coe,spT,sp])
  let _ : Fintype T := Fintype.ofFinite T
  have size : Fintype.card T=5 := by
    rw [←Module.finrank_eq_card_basis b]
    simp [V]
  let f : T≃Fin 5 := Fintype.equivFinOfCardEq size
  let c := b.reindex f
  let e := c.equivFun.toAddEquiv
  have inside (i:Fin 5) : c i∈B := by
    change b.reindex f i∈B
    rw [Module.Basis.reindex_apply]
    simpa only [b,Module.Basis.mk_apply,Finset.mem_coe] using sub (f.symm i).property
  have hit (i:Fin 5) : e (c i)=unit i := funext (c.equivFun_self i)
  refine ⟨e,?_⟩
  intro x hx
  obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
  rcases mem_insert.mp hx with rfl|hn
  · exact mem_image.mpr ⟨c i,inside i,hit i⟩
  · rw [mem_singleton.mp hn]
    exact mem_image.mpr ⟨-c i,neg _ (inside i),(map_neg e _).trans (congrArg Neg.neg (hit i))⟩

theorem centered_orbit (B : Finset V) (size : B.card=22)
    (full : B+B=univ) (neg : ∀ x∈B,-x∈B) (rigid : Rigid B) :
    ∃ e : V ≃+ V, B.image e=vectors representative := by
  obtain ⟨e,units⟩ := basis_coordinates B full neg
  obtain ⟨f,hf⟩ := systematic_orbit (B:=B.image e)
    ⟨(card_image_of_injective _ e.injective).trans size,units,image_neg neg e,image_rigid rigid e⟩
  refine ⟨e.trans f,?_⟩
  simpa only [image_image,AddEquiv.coe_trans,Function.comp_def] using hf

#print axioms basis_coordinates
#print axioms centered_orbit
end Green33GolayAffine
