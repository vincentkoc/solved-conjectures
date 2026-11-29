import Erdos722TripleRelationEquivalence

/-! # Transitivity on pairwise disjoint ordered triples with a fixed dimension profile -/
namespace Erdos722.TripleEquivalence
open Module LinearMap SlopeCensus
noncomputable section
variable {A B C X Y : Type*} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
  [AddCommGroup C] [Module F C] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [Finite A] [Finite B] [Finite C] [Finite X] [Finite Y]

theorem match_sums (f : A →ₗ[F] X) (g : B →ₗ[F] X) (j : C →ₗ[F] X)
    (f' : A →ₗ[F] Y) (g' : B →ₗ[F] Y) (j' : C →ₗ[F] Y)
    (hr : Transverse (sumMap f g j).ker) (hs : Transverse (sumMap f' g' j').ker)
    (dim : finrank F X=finrank F Y)
    (rk : finrank F (sumMap f g j).range=finrank F (sumMap f' g' j').range) :
    ∃ (e : X ≃ₗ[F] Y) (a : A ≃ₗ[F] A) (b : B ≃ₗ[F] B) (c : C ≃ₗ[F] C),
      (∀ x,e (f x)=f' (a x)) ∧ (∀ y,e (g y)=g' (b y)) ∧ (∀ z,e (j z)=j' (c z)) := by
  let p := sumMap f g j
  let q := sumMap f' g' j'
  have rr := p.finrank_range_add_finrank_ker
  have ss := q.finrank_range_add_finrank_ker
  have loss : finrank F p.ker=finrank F q.ker := by change finrank F p.range=finrank F q.range at rk;omega
  obtain ⟨a,b,c,h⟩ := match_relations p.ker q.ker hr hs loss
  let u := a.prodCongr (b.prodCongr c)
  have ker : p.ker=(q.comp u.toLinearMap).ker := Submodule.ext fun x => h x
  obtain ⟨e,eq⟩ := match_maps p (q.comp u.toLinearMap) ker dim
  have atTriple (x y z) : e (f x+(g y+j z))=f' (a x)+(g' (b y)+j' (c z)) := eq (x,y,z)
  exact ⟨e,a,b,c,fun x => by simpa using atTriple x 0 0,
    fun y => by simpa using atTriple 0 y 0,fun z => by simpa using atTriple 0 0 z⟩

private def framing (U : Submodule F X) (V : Submodule F Y) (h : finrank F U=finrank F V) : U →ₗ[F] Y :=
  V.subtype.comp (LinearEquiv.ofFinrankEq U V h).toLinearMap

private theorem frame_range (U : Submodule F X) (V : Submodule F Y) (h : finrank F U=finrank F V) :
    (framing U V h).range=V := by
  rw [framing,range_comp_of_range_eq_top _ (LinearEquiv.range _),Submodule.range_subtype]

private theorem matched_axis {U : Submodule F X} {V : Submodule F Y} {h : finrank F U=finrank F V}
    {e : X ≃ₗ[F] Y} {a : U ≃ₗ[F] U} (eq : ∀ x : U,e x=framing U V h (a x)) (x : X) : x∈U ↔ e x∈V := by
  constructor
  · intro hx
    rw [show e x=framing U V h (a ⟨x,hx⟩) from eq ⟨x,hx⟩]
    exact ((LinearEquiv.ofFinrankEq U V h) (a ⟨x,hx⟩)).2
  · intro hx
    obtain ⟨z,ez⟩ := (LinearEquiv.ofFinrankEq U V h).surjective (⟨e x,hx⟩ : V)
    obtain ⟨y,rfl⟩ := a.surjective z
    have m : e y=e x := (eq y).trans (congrArg Subtype.val ez)
    exact e.injective m ▸ y.2

theorem match_disjoint (U V T : Submodule F X) (U' V' T' : Submodule F Y)
    (a : finrank F U=finrank F U') (b : finrank F V=finrank F V') (c : finrank F T=finrank F T')
    (src : Disjoint U V ∧ Disjoint U T ∧ Disjoint V T)
    (dst : Disjoint U' V' ∧ Disjoint U' T' ∧ Disjoint V' T')
    (dim : finrank F X=finrank F Y) (total : finrank F ↥(U⊔(V⊔T))=finrank F ↥(U'⊔(V'⊔T'))) :
    ∃ e : X ≃ₗ[F] Y,∀ x,(x∈U ↔ e x∈U') ∧ (x∈V ↔ e x∈V') ∧ (x∈T ↔ e x∈T') := by
  let f := framing U U' a
  let g := framing V V' b
  let j := framing T T' c
  have fi : Function.Injective f := Subtype.val_injective.comp (LinearEquiv.ofFinrankEq U U' a).injective
  have gi : Function.Injective g := Subtype.val_injective.comp (LinearEquiv.ofFinrankEq V V' b).injective
  have ji : Function.Injective j := Subtype.val_injective.comp (LinearEquiv.ofFinrankEq T T' c).injective
  have ht : Transverse (sumMap U.subtype V.subtype T.subtype).ker := by
    simpa only [transverse_sum_iff,independentPair_iff,Submodule.range_subtype] using
      And.intro (And.intro U.subtype_injective (And.intro V.subtype_injective src.1))
      (And.intro (And.intro U.subtype_injective (And.intro T.subtype_injective src.2.1))
        (And.intro V.subtype_injective (And.intro T.subtype_injective src.2.2)))
  have hs : Transverse (sumMap f g j).ker := by
    rw [transverse_sum_iff,independentPair_iff,independentPair_iff,independentPair_iff]
    simpa only [f,g,j,frame_range] using And.intro (And.intro fi (And.intro gi dst.1))
      (And.intro (And.intro fi (And.intro ji dst.2.1)) (And.intro gi (And.intro ji dst.2.2)))
  have allRange : finrank F (sumMap U.subtype V.subtype T.subtype).range=finrank F (sumMap f g j).range := by
    rw [sumMap_range,sumMap_range,Submodule.range_subtype,Submodule.range_subtype,Submodule.range_subtype,
      show f.range=U' from frame_range ..,show g.range=V' from frame_range ..,show j.range=T' from frame_range ..]
    exact total
  obtain ⟨e,A,B,C,one,two,three⟩ := match_sums U.subtype V.subtype T.subtype f g j ht hs dim
    allRange
  exact ⟨e,fun x => ⟨matched_axis one x,matched_axis two x,matched_axis three x⟩⟩

#print axioms match_sums
#print axioms match_disjoint
end
end Erdos722.TripleEquivalence
