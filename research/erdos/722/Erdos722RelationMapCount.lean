import Erdos722ThreeSubspaceSums

/-! # Counting three-term sum maps by their relation spaces -/
namespace Erdos722.SlopeCensus
open Module LinearMap
noncomputable section

abbrev RelationMaps (A B C V : Type*) [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] [AddCommGroup V] [Module F V] (h : ℕ) :=
  {f : Three A B C →ₗ[F] V // Transverse f.ker ∧ finrank F f.ker=h}

variable {A B C V : Type*} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
  [AddCommGroup C] [Module F C] [AddCommGroup V] [Module F V]
variable {h : ℕ}

def relationSpace (f : RelationMaps A B C V h) : {W : Grass (Three A B C) h // Transverse W.1} :=
  ⟨⟨f.1.ker,f.2.2⟩,f.2.1⟩

def relationFibre (W : {W : Grass (Three A B C) h // Transverse W.1}) :
    {f : RelationMaps A B C V h // relationSpace f=W} ≃ {f : Three A B C →ₗ[F] V // f.ker=W.1.1} where
  toFun f := ⟨f.1.1,congrArg (fun z => z.1.1) f.2⟩
  invFun f := ⟨⟨f.1,by rw [f.2];exact ⟨W.2,W.1.2⟩⟩,Subtype.ext (Subtype.ext f.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem relationMaps_card [Finite A] [Finite B] [Finite C] [Finite V] :
    Nat.card (RelationMaps A B C V h) =
      relationCount (finrank F A) (finrank F B) (finrank F C) h *
        frameCount (finrank F V) (finrank F A+finrank F B+finrank F C-h) := by
  let : Finite (Three A B C →ₗ[F] V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  rw [← transverse_card]
  apply uniform_fibres relationSpace
  intro W
  rw [Nat.card_congr (relationFibre W),kernel_fibre_card,W.1.2]
  simp [Three,finrank_prod,add_assoc]

#print axioms relationFibre
#print axioms relationMaps_card
end
end Erdos722.SlopeCensus
