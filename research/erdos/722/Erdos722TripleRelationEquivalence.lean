import Erdos722FramedSubspaceTriples
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Extending prescribed changes of coordinates on a relation space -/
namespace Erdos722.TripleEquivalence
open Module LinearMap SlopeCensus
noncomputable section
variable {A B X Y : Type*} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [Finite X] [Finite Y]

theorem match_embeddings (f : A →ₗ[F] X) (g : A →ₗ[F] Y)
    (hf : Function.Injective f) (hg : Function.Injective g) (dim : finrank F X=finrank F Y) :
    ∃ e : X ≃ₗ[F] Y,∀ a,e (f a)=g a := by
  let e := LinearEquiv.ofFinrankEq _ _ dim
  let h := e.toLinearMap.comp f
  let m := (LinearEquiv.ofInjective h (e.injective.comp hf)).symm.trans (LinearEquiv.ofInjective g hg)
  obtain ⟨b,hb⟩ := Submodule.exists_linearEquiv_restrict_eq m
  refine ⟨e.trans b,fun a => ?_⟩
  have k := hb (h.rangeRestrict a)
  have v : m (h.rangeRestrict a)=(LinearEquiv.ofInjective g hg) a := by
    change (LinearEquiv.ofInjective g hg) ((LinearEquiv.ofInjective h (e.injective.comp hf)).symm ((LinearEquiv.ofInjective h (e.injective.comp hf)) a))=_
    rw [LinearEquiv.symm_apply_apply]
  rw [v] at k
  exact k.symm

theorem match_maps (f : A →ₗ[F] X) (g : A →ₗ[F] Y) (hk : f.ker=g.ker)
    (dim : finrank F X=finrank F Y) : ∃ e : X ≃ₗ[F] Y,∀ a,e (f a)=g a := by
  let K := f.ker
  have incl : K≤g.ker := hk.le
  let a := K.liftQ f le_rfl
  let b := K.liftQ g incl
  have ha : Function.Injective a := ker_eq_bot.mp (K.ker_liftQ_eq_bot f le_rfl le_rfl)
  have hb : Function.Injective b := ker_eq_bot.mp (K.ker_liftQ_eq_bot g incl hk.ge)
  obtain ⟨e,he⟩ := match_embeddings a b ha hb dim
  exact ⟨e,fun x => he (K.mkQ x)⟩

variable {C : Type*} [AddCommGroup C] [Module F C] [Finite A] [Finite B] [Finite C]

theorem match_relations (R S : Submodule F (Three A B C)) (hr : Transverse R) (hs : Transverse S)
    (dim : finrank F R=finrank F S) :
    ∃ (a : A ≃ₗ[F] A) (b : B ≃ₗ[F] B) (c : C ≃ₗ[F] C),
      ∀ t : Three A B C,t∈R ↔ (a t.1,b t.2.1,c t.2.2)∈S := by
  let l := LinearEquiv.ofFinrankEq _ _ dim
  obtain ⟨a,ha⟩ := match_embeddings (prA.comp R.subtype) ((prA.comp S.subtype).comp l.toLinearMap)
    hr.1 (hs.1.comp l.injective) rfl
  obtain ⟨b,hb⟩ := match_embeddings (prB.comp R.subtype) ((prB.comp S.subtype).comp l.toLinearMap)
    hr.2.1 (hs.2.1.comp l.injective) rfl
  obtain ⟨c,hc⟩ := match_embeddings (prC.comp R.subtype) ((prC.comp S.subtype).comp l.toLinearMap)
    hr.2.2 (hs.2.2.comp l.injective) rfl
  let u := a.prodCongr (b.prodCongr c)
  have ev (r : R) : u r.1=(l r).1 := Prod.ext (ha r) (Prod.ext (hb r) (hc r))
  refine ⟨a,b,c,fun t => ⟨fun h => ?_,fun h => ?_⟩⟩
  · change u t∈S
    rw [show u t=(l ⟨t,h⟩).1 from ev ⟨t,h⟩]
    exact (l ⟨t,h⟩).2
  · obtain ⟨r,eq⟩ := l.surjective (⟨u t,h⟩ : S)
    exact u.injective ((ev r).trans (congrArg Subtype.val eq)) ▸ r.2

#print axioms match_maps
#print axioms match_relations
end
end Erdos722.TripleEquivalence
