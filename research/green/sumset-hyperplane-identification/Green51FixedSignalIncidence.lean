import Green51InjectionSignalCounts

/-! # Counting the matrices with exactly one preimage of a signal -/

open scoped Pointwise

namespace Green51AdaptiveFlatIdentification
open Finset Green53BasisHoles Module
open scoped Classical
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
attribute [local instance] matrixFintype

noncomputable def singletonRows {h : ℕ} (y : Cube h) := (univ : Finset (V →ₗ[ZMod 2] Cube h)).filter
  (fun f => (univ.filter (fun a : V => f a=y)).card=1)

theorem unique_fibre_iff {h : ℕ} (y : Cube h) (L : V →ₗ[ZMod 2] Cube h) :
    (univ.filter (fun a : V => L a=y)).card=1 ↔ Function.Injective L ∧ y∈Set.range L := by
  let F := univ.filter (fun a : V => L a=y)
  change F.card=1 ↔ _
  constructor
  · intro one
    obtain ⟨a,e⟩ := card_eq_one.mp one
    have ay : L a=y := (mem_filter.mp (show a∈F by rw [e];exact mem_singleton_self a)).2
    refine ⟨?_,⟨a,ay⟩⟩
    intro u v eqn
    have inside : a+(u-v)∈F := mem_filter.mpr ⟨mem_univ _,by rw [map_add,map_sub,eqn,sub_self,add_zero,ay]⟩
    rw [e,mem_singleton] at inside
    exact sub_eq_zero.mp (add_eq_left.mp inside)
  · rintro ⟨inj,a,rfl⟩
    refine card_eq_one.mpr ⟨a,?_⟩
    ext u
    simp [F,inj.eq_iff]

theorem signal_count {h : ℕ} (y : Cube h) : (singletonRows (V:=V) y).card=(through (V:=V) y).card := by
  let F := singletonRows (V:=V) y
  let G := through (V:=V) y
  let e : ↥F ≃ ↥G :=
    { toFun := fun f => ⟨⟨f.val,((unique_fibre_iff y f.val).mp (mem_filter.mp f.property).2).1⟩,
        mem_filter.mpr ⟨mem_univ _,((unique_fibre_iff y f.val).mp (mem_filter.mp f.property).2).2⟩⟩
      invFun := fun g => ⟨g.val.val,mem_filter.mpr ⟨mem_univ _,(unique_fibre_iff y g.val.val).mpr
        ⟨g.val.property,(mem_filter.mp g.property).2⟩⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem pointed_balance {h : ℕ} {y : Cube h} (nz : y≠0) :
    (2^h-1)*(singletonRows (V:=V) y).card=(Fintype.card V-1)*Nat.card (Embed V h) := by
  let T := (univ : Finset (Cube h)).erase 0
  have row (f : Embed V h) : (∑ u∈T,if u∈Set.range f.val then (1:ℕ) else 0)=Fintype.card V-1 := by
    have id : T.filter (fun u => u∈Set.range f.val)=(univ.image (fun v : V => f.val v)).erase 0 := by
      ext u
      simp [T,Set.mem_range]
    rw [←sum_filter,id]
    have z : (0:Cube h)∈univ.image (fun v : V => f.val v) := mem_image.mpr ⟨0,mem_univ _,map_zero _⟩
    simp only [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem z,card_image_of_injective _ f.property,card_univ] <;> simp
  have tall : ∑ u∈T,(through (V:=V) u).card=Nat.card (Embed V h)*(Fintype.card V-1) := by
    unfold through
    simp_rw [card_filter]
    rw [sum_comm]
    simp only [row,sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card] <;> simp
  have same : (∑ u∈T,(through (V:=V) u).card)=T.card*(through (V:=V) y).card := by
    calc
      _ = ∑ _u∈T,(through (V:=V) y).card := sum_congr rfl fun u hu => embeddings_through (mem_erase.mp hu).1 nz
      _ = _ := by simp
  have tc : T.card=2^h-1 := by simp [T,Cube,Fintype.card_fun,ZMod.card]
  rw [same,tc,←signal_count] at tall
  exact tall.trans (Nat.mul_comm ..)

end Green51AdaptiveFlatIdentification

#print axioms Green51AdaptiveFlatIdentification.unique_fibre_iff
#print axioms Green51AdaptiveFlatIdentification.signal_count
#print axioms Green51AdaptiveFlatIdentification.pointed_balance
