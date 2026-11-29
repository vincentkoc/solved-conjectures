import Erdos722TransverseRelationSpaces
import Erdos722FramesByKernel

/-! # Pairwise disjoint images and the kernel of a three-term sum -/
namespace Erdos722.SlopeCensus
open Module LinearMap
noncomputable section

variable {A B C V : Type*} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
  [AddCommGroup C] [Module F C] [AddCommGroup V] [Module F V]

def independentPair (f : A →ₗ[F] V) (g : B →ₗ[F] V) :=
  ∀ a b, f a+g b=0 → a=0 ∧ b=0

theorem independentPair_iff (f : A →ₗ[F] V) (g : B →ₗ[F] V) :
    independentPair f g ↔ Function.Injective f ∧ Function.Injective g ∧ Disjoint f.range g.range := by
  constructor
  · intro h
    refine ⟨ker_eq_bot.mp (ker_eq_bot'.mpr (fun a ha => (h a 0 (by simpa using ha)).1)),
      ker_eq_bot.mp (ker_eq_bot'.mpr (fun b hb => (h 0 b (by simpa using hb)).2)),?_⟩
    apply Submodule.disjoint_def.mpr
    rintro x ⟨a,rfl⟩ ⟨b,e⟩
    have z := (h a (-b) (by simp [e])).1
    simp [z]
  · rintro ⟨i,j,ds⟩ a b eq
    have both : f a∈g.range := ⟨-b,by rw [map_neg,←eq_neg_of_add_eq_zero_left eq]⟩
    have az := Submodule.disjoint_def.mp ds (f a) ⟨a,rfl⟩ both
    rw [az,zero_add] at eq
    exact ⟨i (az.trans f.map_zero.symm),j (eq.trans g.map_zero.symm)⟩

def sumMap (f : A →ₗ[F] V) (g : B →ₗ[F] V) (j : C →ₗ[F] V) := f.coprod (g.coprod j)

theorem projection_zero {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    (W : Submodule F X) (q : X →ₗ[F] Y) :
    Function.Injective (q.comp W.subtype) ↔ ∀ x∈W,q x=0 → x=0 := by
  constructor
  · intro h x hx eq
    exact congrArg Subtype.val (h (a₁:=⟨x,hx⟩) (a₂:=0) (by simpa using eq))
  · intro h
    exact ker_eq_bot.mp (ker_eq_bot'.mpr fun x hx => Subtype.ext (h x x.2 hx))

theorem transverse_sum_iff (f : A →ₗ[F] V) (g : B →ₗ[F] V) (j : C →ₗ[F] V) :
    Transverse (sumMap f g j).ker ↔ independentPair f g ∧ independentPair f j ∧ independentPair g j := by
  rw [Transverse,projection_zero,projection_zero,projection_zero]
  have val (a b c) : sumMap f g j (a,b,c)=f a+(g b+j c) := rfl
  constructor
  · rintro ⟨one,two,three⟩
    refine ⟨fun a b eq => ?_,fun a c eq => ?_,fun b c eq => ?_⟩
    · have e := three (a,b,0) (by simpa [mem_ker,val] using eq) rfl
      exact ⟨congrArg Prod.fst e,congrArg (fun v => v.2.1) e⟩
    · have e := two (a,0,c) (by simpa [mem_ker,val] using eq) rfl
      exact ⟨congrArg Prod.fst e,congrArg (fun v => v.2.2) e⟩
    · have e := one (0,b,c) (by simpa [mem_ker,val] using eq) rfl
      exact ⟨congrArg (fun v => v.2.1) e,congrArg (fun v => v.2.2) e⟩
  · rintro ⟨ab,ac,bc⟩
    constructor
    · rintro ⟨a,b,c⟩ hx (rfl : a=0)
      obtain ⟨rfl,rfl⟩ := bc b c (by simpa [mem_ker,val] using hx)
      rfl
    constructor
    · rintro ⟨a,b,c⟩ hx (rfl : b=0)
      obtain ⟨rfl,rfl⟩ := ac a c (by simpa [mem_ker,val] using hx)
      rfl
    · rintro ⟨a,b,c⟩ hx (rfl : c=0)
      obtain ⟨rfl,rfl⟩ := ab a b (by simpa [mem_ker,val] using hx)
      rfl

theorem sumMap_range (f : A →ₗ[F] V) (g : B →ₗ[F] V) (j : C →ₗ[F] V) :
    (sumMap f g j).range=f.range⊔(g.range⊔j.range) := by simp [sumMap,range_coprod]

#print axioms independentPair_iff
#print axioms transverse_sum_iff
#print axioms sumMap_range
end
end Erdos722.SlopeCensus
