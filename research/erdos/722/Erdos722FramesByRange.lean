import Erdos722BinaryFrameCounts
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/-! # Recording the range of a binary frame and counting its fibres -/
namespace Erdos722.SlopeCensus
open Finset Module
noncomputable section

abbrev Grass (V : Type*) [AddCommGroup V] [Module F V] (k : ℕ) :=
  {W : Submodule F V // finrank F W=k}

def gauss (n k : ℕ) := frameCount n k/basisCount k

theorem basisCount_pos (k : ℕ) : 0<basisCount k := by
  unfold basisCount frameCount
  apply Finset.prod_pos
  intro i _
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) i.isLt)

theorem uniform_fibres {A B : Type*} [Finite A] [Finite B] (f : A → B) (n : ℕ)
    (size : ∀ b,Nat.card {a // f a=b}=n) : Nat.card A=Nat.card B*n := by
  classical
  let := Fintype.ofFinite B
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  simp only [size,sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

variable {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
variable [Finite U] [Finite V]

instance : Finite (Frame U V) := Finite.of_injective (fun f : Frame U V => ⇑f.1)
  (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))

instance (k : ℕ) : Finite (Grass V k) := Finite.of_injective (fun W : Grass V k => (W.1:Set V))
  (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

def frameRange (f : Frame U V) : Grass V (finrank F U) :=
  ⟨LinearMap.range f.1,LinearMap.finrank_range_of_inj f.2⟩

def rangeFibre (W : Grass V (finrank F U)) : {f : Frame U V // frameRange f=W} ≃ Frame U W.1 where
  toFun z := ⟨LinearMap.codRestrict W.1 z.1.1 (fun x => (show LinearMap.range z.1.1=W.1 from congrArg Subtype.val z.2) ▸ ⟨x,rfl⟩),
    fun _ _ eq => z.1.2 (congrArg Subtype.val eq)⟩
  invFun f := ⟨⟨W.1.subtype.comp f.1,Subtype.val_injective.comp f.2⟩,by
    apply Subtype.ext
    change (W.1.subtype.comp f.1).range=W.1
    have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank W.2.symm).mp f.2
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr onto,Submodule.map_top,Submodule.range_subtype]⟩
  left_inv f := by apply Subtype.ext;apply Subtype.ext;ext;rfl
  right_inv f := by apply Subtype.ext;ext;rfl

theorem grass_card (k : ℕ) : Nat.card (Grass V k)=gauss (finrank F V) k := by
  have fibre (W : Grass V (finrank F (Plane k))) :
      Nat.card {f : Frame (Plane k) V // frameRange f=W}=basisCount k := by
    rw [Nat.card_congr (rangeFibre W),frame_card_all,W.2]
    simp [Plane,basisCount]
  have count := uniform_fibres (frameRange (U:=Plane k) (V:=V)) (basisCount k) fibre
  rw [frame_card_all] at count
  simp only [Plane,finrank_fin_fun] at count
  rw [gauss,count,Nat.mul_div_cancel _ (basisCount_pos k)]

#print axioms uniform_fibres
#print axioms rangeFibre
#print axioms grass_card
end
end Erdos722.SlopeCensus
