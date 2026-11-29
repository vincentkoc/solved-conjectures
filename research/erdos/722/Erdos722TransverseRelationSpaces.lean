import Erdos722RestrictedFrames

/-! # Relation spaces with three injective coordinate projections -/
namespace Erdos722.SlopeCensus
open Module LinearMap
noncomputable section

variable {A B C L : Type*} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
  [AddCommGroup C] [Module F C] [AddCommGroup L] [Module F L]

abbrev Three (A B C : Type*) := A × B × C

def prA : Three A B C →ₗ[F] A := fst F A (B×C)
def prB : Three A B C →ₗ[F] B := (fst F B C).comp (snd F A (B×C))
def prC : Three A B C →ₗ[F] C := (snd F B C).comp (snd F A (B×C))

def Transverse (W : Submodule F (Three A B C)) :=
  Function.Injective (prA.comp W.subtype) ∧ Function.Injective (prB.comp W.subtype) ∧
    Function.Injective (prC.comp W.subtype)

theorem injective_range_projection {X Y : Type*} [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] (f : Frame L X) (q : X →ₗ[F] Y) :
    Function.Injective (q.comp f.1.range.subtype) ↔ Function.Injective (q.comp f.1) := by
  constructor
  · intro h x y same
    exact f.2 (congrArg Subtype.val (h (a₁:=f.1.rangeRestrict x) (a₂:=f.1.rangeRestrict y) same))
  · intro h x y same
    obtain ⟨x,hx⟩ := x
    obtain ⟨y,hy⟩ := y
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact Subtype.ext (congrArg f.1 (h same))

theorem transverse_range (f : Frame L (Three A B C)) :
    Transverse f.1.range ↔ Function.Injective (prA.comp f.1) ∧
      Function.Injective (prB.comp f.1) ∧ Function.Injective (prC.comp f.1) := by
  simp only [Transverse,injective_range_projection f]

def threeFrames : {f : Frame L (Three A B C) // Transverse f.1.range} ≃
    (Frame L A × Frame L B × Frame L C) where
  toFun t := let h := (transverse_range t.1).mp t.2
             (⟨prA.comp t.1.1,h.1⟩,⟨prB.comp t.1.1,h.2.1⟩,⟨prC.comp t.1.1,h.2.2⟩)
  invFun t := by
    let f : Frame L (Three A B C) := ⟨t.1.1.prod (t.2.1.1.prod t.2.2.1),
      fun _ _ eq => t.1.2 (congrArg Prod.fst eq)⟩
    exact ⟨f,(transverse_range f).mpr ⟨t.1.2,t.2.1.2,t.2.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def relationCount (a b c h : ℕ) := frameCount a h*frameCount b h*frameCount c h/basisCount h

theorem transverse_card [Finite A] [Finite B] [Finite C] (h : ℕ) :
    Nat.card {W : Grass (Three A B C) h // Transverse W.1} =
      relationCount (finrank F A) (finrank F B) (finrank F C) h := by
  have count := chosen_frame_count (U:=Plane h) (V:=Three A B C) Transverse
  rw [Nat.card_congr threeFrames,Nat.card_prod,Nat.card_prod,frame_card_all,frame_card_all,frame_card_all] at count
  rw [show finrank F (Plane h)=h from finrank_fin_fun F] at count
  rw [relationCount,mul_assoc, count,Nat.mul_div_cancel _ (basisCount_pos h)]

#print axioms threeFrames
#print axioms transverse_card
end
end Erdos722.SlopeCensus
