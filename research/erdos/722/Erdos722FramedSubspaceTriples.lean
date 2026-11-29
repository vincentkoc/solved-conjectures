import Erdos722RelationMapCount

/-! # Expressing maps with transverse kernel as framed triples of subspaces -/
namespace Erdos722.SlopeCensus
open Module LinearMap
noncomputable section

variable {A B C V : Type*} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
  [AddCommGroup C] [Module F C] [AddCommGroup V] [Module F V]

def tripleShape (n h : ℕ) (U W T : Submodule F V) :=
  Disjoint U W ∧ Disjoint U T ∧ Disjoint W T ∧ n-finrank F ↥(U⊔(W⊔T))=h

def sumEquiv : ((A →ₗ[F] V) × (B →ₗ[F] V) × (C →ₗ[F] V)) ≃ (Three A B C →ₗ[F] V) :=
  ((Equiv.refl _).prodCongr (coprodEquiv F).toEquiv).trans (coprodEquiv F).toEquiv

theorem sumEquiv_apply (f : A →ₗ[F] V) (g : B →ₗ[F] V) (j : C →ₗ[F] V) :
    sumEquiv (f,g,j)=sumMap f g j := rfl

variable [Finite A] [Finite B] [Finite C]

theorem sum_condition (f : A →ₗ[F] V) (g : B →ₗ[F] V) (j : C →ₗ[F] V) (h : ℕ) :
    (Transverse (sumMap f g j).ker ∧ finrank F (sumMap f g j).ker=h) ↔
      Function.Injective f ∧ Function.Injective g ∧ Function.Injective j ∧
        tripleShape (finrank F A+finrank F B+finrank F C) h f.range g.range j.range := by
  have rank := finrank_range_add_finrank_ker (sumMap f g j)
  rw [sumMap_range] at rank
  simp only [finrank_prod] at rank
  have loss : finrank F (sumMap f g j).ker=finrank F A+finrank F B+finrank F C-finrank F ↥(f.range⊔(g.range⊔j.range)) := by omega
  rw [transverse_sum_iff,independentPair_iff,independentPair_iff,independentPair_iff,loss]
  unfold tripleShape
  tauto

abbrev FramedTriples (A B C V : Type*) [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] [AddCommGroup V] [Module F V] (h : ℕ) :=
  {t : Frame A V × Frame B V × Frame C V // tripleShape (finrank F A+finrank F B+finrank F C) h
    t.1.1.range t.2.1.1.range t.2.2.1.range}

def framedRelations (h : ℕ) : FramedTriples A B C V h ≃ RelationMaps A B C V h := by
  let Q := fun t : (A →ₗ[F] V) × (B →ₗ[F] V) × (C →ₗ[F] V) =>
    Function.Injective t.1 ∧ Function.Injective t.2.1 ∧ Function.Injective t.2.2 ∧
    tripleShape (finrank F A+finrank F B+finrank F C) h t.1.range t.2.1.range t.2.2.range
  let forget : FramedTriples A B C V h ≃ {t // Q t} := {
    toFun := fun z => ⟨(z.1.1.1,z.1.2.1.1,z.1.2.2.1),z.1.1.2,z.1.2.1.2,z.1.2.2.2,z.2⟩
    invFun := fun z => ⟨(⟨z.1.1,z.2.1⟩,⟨z.1.2.1,z.2.2.1⟩,⟨z.1.2.2,z.2.2.2.1⟩),z.2.2.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact forget.trans (sumEquiv.subtypeEquiv fun t => (sum_condition t.1 t.2.1 t.2.2 h).symm)

#print axioms sum_condition
#print axioms framedRelations
end
end Erdos722.SlopeCensus
