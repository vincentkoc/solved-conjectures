import Erdos722LabelledMotionNormalizer
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! # Counting all labelled normalizing permutations -/
namespace Erdos722.MotionNormalizer
open Equiv Finset FourPoint LatinFillings MaximalMotions EditSpectrum IndexTwoMotions QuadSwitch PathTransport
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

abbrev Base (d : ℕ) := {b : Perm (Cube d) // ∀ x y z,b (x+y+z)=b x+b y+b z}

private theorem cube_twice (x : Cube d) : x+x=0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

def baseMap (q : (Cube d ≃ₗ[ZMod 2] Cube d) × Cube d) : Base d := by
  let e := q.1.toEquiv.trans (Equiv.addRight q.2)
  refine ⟨e,fun x y z => ?_⟩
  change q.1 (x+y+z)+q.2=(q.1 x+q.2)+(q.1 y+q.2)+(q.1 z+q.2)
  rw [map_add,map_add]
  calc _ = (q.2+q.2)+(q.1 x+q.1 y+q.1 z+q.2) := by rw [cube_twice,zero_add]
       _ = _ := by ac_rfl

def baseCoordinates (d : ℕ) : ((Cube d ≃ₗ[ZMod 2] Cube d) × Cube d) ≃ Base d := by
  refine Equiv.ofBijective baseMap ⟨?_,?_⟩
  · rintro ⟨l,x⟩ ⟨m,y⟩ h
    have atSite (i : Cube d) : l i+x=m i+y := Equiv.congr_fun (congrArg Subtype.val h) i
    have xy : x=y := by simpa using atSite 0
    subst y
    exact Prod.ext (LinearEquiv.ext fun i => add_right_cancel (atSite i)) rfl
  · rintro ⟨b,hb⟩
    let a := b 0
    let f (x : Cube d) := b x+a
    have f0 : f 0=0 := cube_twice a
    have add (x y : Cube d) : f (x+y)=f x+f y := by
      have eq := hb x 0 y
      rw [add_zero] at eq
      change b (x+y)+a=(b x+a)+(b y+a)
      rw [eq]
      dsimp only [a]
      ac_rfl
    let l : Cube d →ₗ[ZMod 2] Cube d := {
      toFun := f, map_add' := add, map_smul' := by
        intro c x
        rcases (show ∀ i : ZMod 2,i=0 ∨ i=1 by decide) c with rfl|rfl <;> simp [f0] }
    have inj : Function.Injective l := fun x y h => b.injective (add_right_cancel (show b x+a=b y+a from h))
    let g := LinearEquiv.ofBijective l ((Finite.injective_iff_bijective).mp inj)
    refine ⟨(g,a),Subtype.ext (Equiv.ext fun x => ?_)⟩
    change b x+a+a=b x
    rw [add_assoc,cube_twice,add_zero]

theorem base_card (d : ℕ) : Nat.card (Base d)=2^d*∏ i : Fin d,(2^d-2^i.val) := by
  let b := Pi.basisFun (ZMod 2) (Fin d)
  let G := Matrix.GeneralLinearGroup (Fin d) (ZMod 2)
  let e : G ≃ (Cube d ≃ₗ[ZMod 2] Cube d) := ((Matrix.GeneralLinearGroup.toLin' b).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Cube d))).toEquiv
  rw [←Nat.card_congr (baseCoordinates d),Nat.card_prod,←Nat.card_congr e]
  have cg : Nat.card G=∏ i : Fin d,(2^d-2^i.val) := by simpa [G] using Matrix.card_GL_field (𝔽:=ZMod 2) d
  have cp : Nat.card (Cube d)=2^d := by simp [Cube,Nat.card_eq_fintype_card]
  rw [cg,cp,mul_comm]

abbrev Parameters (d : ℕ) := Base d × Colour × (Cube d → Fibre)

def asPerm (p : Parameters d) := pointForm p.1.1 p.2.1 p.2.2

theorem asPerm_injective : Function.Injective (asPerm (d:=d)) := by
  rintro ⟨⟨b,hb⟩,s,t⟩ ⟨⟨c,hc⟩,r,u⟩ eq
  have atSite (x : Cube d) (a : Fibre) : (b x,move s a+t x)=(c x,move r a+u x) :=
    Equiv.congr_fun eq (x,a)
  have bc : b=c := Equiv.ext fun x => congrArg Prod.fst (atSite x 0)
  have tu : t=u := funext fun x => by simpa only [move_zero,zero_add] using congrArg Prod.snd (atSite x 0)
  subst u
  have sr := move_faithful (s:=s) (r:=r) fun a => add_right_cancel (congrArg Prod.snd (atSite 0 a))
  subst c; subst r; rfl

def enumerate (hd : 2≤d) : Parameters d ≃ Subgroup.normalizer (fields d) := by
  refine Equiv.ofBijective (fun q => ⟨asPerm q,form_normalizes q.1.1 q.2.1 q.2.2 q.1.2⟩) ⟨?_,?_⟩
  · exact fun a b h => asPerm_injective (congrArg Subtype.val h)
  · intro e
    obtain ⟨b,s,t,h,eq⟩ := normal_form hd e.prop
    exact ⟨(⟨b,h⟩,s,t),Subtype.ext eq.symm⟩

def order (d : ℕ) := 4^(2^d)*6*(2^d*∏ i : Fin d,(2^d-2^i.val))

theorem normalizer_card (hd : 2≤d) : Nat.card (Subgroup.normalizer (fields d))=order d := by
  have perm : Nat.card Colour=6 := by rw [Nat.card_eq_fintype_card];decide +kernel
  have cone : Nat.card (Cube d → Fibre)=4^(2^d) := by simp [Nat.card_eq_fintype_card,Cube,Fibre]
  rw [←Nat.card_congr (enumerate hd)]
  change Nat.card (Base d × Colour × (Cube d → Fibre))=_
  rw [Nat.card_prod,Nat.card_prod,base_card,perm,cone,order]
  ac_rfl

theorem labelled_normalizer_card (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    Nat.card (Subgroup.normalizer (automorphisms (design d hd (cosets g u)) : Set (Perm (Fin (4*2^d)))))=order d := by
  let N := Subgroup.normalizer (automorphisms (design d hd (cosets g u)) : Set (Perm (Fin (4*2^d))))
  let m := (labels g).permCongrHom
  have mem (p : Perm (Point d)) : m p∈N ↔ p∈Subgroup.normalizer (fields d) :=
    transport_normalizer m (maximal_group_chart hd g u) p
  let e : Subgroup.normalizer (fields d) ≃ N := {
    toFun := fun p => ⟨m p.1,(mem _).mpr p.2⟩
    invFun := fun q => ⟨m.symm q.1,(mem _).mp (by rw [m.apply_symm_apply]; exact q.2)⟩
    left_inv := fun p => Subtype.ext (m.symm_apply_apply p.1)
    right_inv := fun p => Subtype.ext (m.apply_symm_apply p.1) }
  exact (Nat.card_congr e).symm.trans (normalizer_card (by omega))

#print axioms labelled_normalizer_card
#print axioms base_card
#print axioms asPerm_injective
#print axioms normalizer_card
end
end Erdos722.MotionNormalizer
