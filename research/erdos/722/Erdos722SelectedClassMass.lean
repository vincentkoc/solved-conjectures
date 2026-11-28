import Erdos722FullPointMotionCount

/-! # Weights of ordinary point-isomorphism classes selected by their motions -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def selectedClasses (d : ℕ) (hd : 3≤d) (W : Finset (Cube d → Fibre) → Prop) :=
  ((univ : Finset (AllFillings d)).filter fun a => W (motions (pathArray d hd) a)).image (fillingClass d hd)

private theorem fibre_size {d : ℕ} (hd : 3≤d) (a : AllFillings d) :
    ((univ : Finset (AllFillings d)).filter fun b => fillingClass d hd b=fillingClass d hd a).card*
      ((motions (pathArray d hd) a).card+1)=4^(2^d) := by
  let G := Cube d → Fibre
  let X := AllFillings d
  let : AddAction G X := shiftAction d hd
  let F := (univ : Finset X).filter fun b => fillingClass d hd b=fillingClass d hd a
  have e : F ≃ AddAction.orbit G a := Equiv.subtypeEquivRight fun b => by
    simp only [F,mem_filter,mem_univ,true_and,AddAction.mem_orbit_iff]
    exact eq_comm.trans (filling_class_iff hd a b)
  have s : Nat.card (AddAction.stabilizer G a)=(motions (pathArray d hd) a).card+1 := by
    rw [←all_motion_card hd a]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun t => (preserves_iff_translate (pathArray d hd) a t).symm)
  change F.card*_=_
  rw [←Nat.card_eq_finsetCard, Nat.card_congr e,←s,←Nat.card_prod,
      Nat.card_congr (AddAction.orbitProdStabilizerEquivAddGroup G a)]
  simp [G,Cube,Fibre,Nat.card_eq_fintype_card]

private theorem weighted_image {X Y Z : Type*} [Fintype X] [DecidableEq Y] (f : X → Y)
    (m : X → Z) (score : Z → ℕ) (W : Z → Prop) (g : ℕ)
    (stable : ∀ a b, f a=f b → m a=m b)
    (weight : ∀ a, (univ.filter (fun b => f b=f a)).card*score (m a)=g) :
    ((univ.filter fun a => W (m a)).image f).card*g=
      ∑ a : X, if W (m a) then score (m a) else 0 := by
  classical
  let A := univ.filter fun a => W (m a)
  let C := A.image f
  have into : ∀ a∈A, f a∈C := fun _ h => mem_image_of_mem _ h
  have each (c) (hc : c∈C) :
      (∑ b∈A.filter (fun b => f b=c), score (m b))=g := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    have wa : W (m a) := (mem_filter.mp ha).2
    have full : A.filter (fun b => f b=f a)=univ.filter (fun b => f b=f a) := by
      ext b
      simp only [A,mem_filter,mem_univ,true_and]
      constructor
      · exact And.right
      · intro e
        exact ⟨(stable b a e).symm ▸ wa,e⟩
    rw [full]
    calc
      _=∑ _b∈univ.filter (fun b => f b=f a), score (m a) := by
        apply sum_congr rfl
        intro b hb
        rw [stable b a (mem_filter.mp hb).2]
      _=_ := by rw [sum_const,nsmul_eq_mul];exact weight a
  change C.card*g=_
  calc
    _=∑ _c∈C,g := by simp
    _=∑ c∈C,∑ b∈A.filter (fun b => f b=c),score (m b) := sum_congr rfl (fun c hc => (each c hc).symm)
    _=∑ b∈A,score (m b) := sum_fiberwise_of_maps_to into _
    _=_ := by simp only [A,sum_filter]

/-- Each selected class contributes exactly the size of the translation group
when each labelled filling is weighted by the order of its full point group. -/
theorem selected_class_mass (d : ℕ) (hd : 3≤d) (W : Finset (Cube d → Fibre) → Prop) :
    (selectedClasses d hd W).card*4^(2^d)=∑ a : AllFillings d,
      if W (motions (pathArray d hd) a) then (motions (pathArray d hd) a).card+1 else 0 :=
  weighted_image (fillingClass d hd) (motions (pathArray d hd)) (fun S => S.card+1) W _
    (fun _ _ => motions_class hd) (fibre_size hd)

#print axioms selectedClasses
#print axioms selected_class_mass
end
end Erdos722.PathTransport
