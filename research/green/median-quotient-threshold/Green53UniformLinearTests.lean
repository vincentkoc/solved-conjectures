import Green53UniformFiniteSamples

/-! # Uniform frequencies under linear quotients -/

open scoped Pointwise

open Finset
namespace Green53MedianQuotientThreshold
open scoped Classical
local notation "F" => ZMod 2
variable {V W : Type*} [Fintype V] [Fintype W] [AddCommGroup V] [AddCommGroup W]
  [Module F V] [Module F W]

theorem linear_fibres (Q : V→ₗ[F] W) (onto : Function.Surjective Q) (a : W) :
    (univ.filter fun x => Q x=a).card=Fintype.card Q.ker := by
  classical
  obtain ⟨p,rfl⟩ := onto a
  let e : Q.ker ≃ (univ.filter fun x => Q x=Q p) := {
    toFun := fun x => ⟨p+x.val,mem_filter.mpr ⟨mem_univ _,by rw [map_add,LinearMap.mem_ker.mp x.property,add_zero]⟩⟩
    invFun := fun y => ⟨y.val-p,by rw [LinearMap.mem_ker,map_sub,(mem_filter.mp y.property).2,sub_self]⟩
    left_inv := fun x => by apply Subtype.ext; change p+x.val-p=x.val; abel
    right_inv := fun y => by apply Subtype.ext; change p+(y.val-p)=y.val; abel }
  rw [Fintype.card_congr e,Fintype.card_coe]

theorem linear_pull (Q : V→ₗ[F] W) (onto : Function.Surjective Q) (P : W→Prop) :
    mass (fun x => P (Q x))=mass P := mass_pull _ _ (linear_fibres Q onto) _

theorem post_surjective (Q : V→ₗ[F] W) (onto : Function.Surjective Q) (ι : Type*) :
    Function.Surjective (Q.compLeft ι) := by
  intro y
  choose x hx using fun i => onto (y i)
  exact ⟨x,funext hx⟩

theorem word_pull (Q : V→ₗ[F] W) (onto : Function.Surjective Q) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (P : (ι→W)→Prop) :
    mass (fun w : ι→V => P (fun j => Q (w j)))=mass P :=
  linear_pull (Q.compLeft ι) (post_surjective Q onto ι) P

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.linear_fibres
#print axioms Green53MedianQuotientThreshold.linear_pull
#print axioms Green53MedianQuotientThreshold.post_surjective
#print axioms Green53MedianQuotientThreshold.word_pull
