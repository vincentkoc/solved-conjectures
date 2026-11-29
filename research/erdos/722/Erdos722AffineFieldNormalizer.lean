import Erdos722ComplementaryAffineSupports
import Erdos722IntrinsicFourFibres
import Erdos722LatinShiftSeparation

/-! # The permutation normalizer of the affine translation fields -/
namespace Erdos722.MotionNormalizer
open Equiv FourPoint LatinFillings PathTransport
noncomputable section
variable {d : ℕ}

abbrev Point (d : ℕ) := Cube d × Fibre
abbrev shift (f : Cube d → Fibre) : Perm (Point d) := pointForm 1 1 f

theorem shift_apply (f : Cube d → Fibre) (p : Point d) : shift f p=(p.1,p.2+f p.1) := by
  change (_,move 1 p.2+_)=_
  rw [move_one]
  rfl

def fields (d : ℕ) : Set (Perm (Point d)) := {p | ∃ f, Aff f ∧ p=shift f}

private theorem const_aff (a : Fibre) : Aff (d:=d) (fun _ => a) := by
  intro x y z
  change a=a+a+a
  rw [fibre_double,zero_add]

theorem same_orbit (p q : Point d) : (∃ n∈fields d,n p=q) ↔ p.1=q.1 := by
  constructor
  · rintro ⟨_,⟨f,_,rfl⟩,e⟩
    simpa only [shift_apply] using congrArg Prod.fst e
  · intro h
    exact ⟨_,⟨_,const_aff (p.2+q.2),rfl⟩,by
      rw [shift_apply]
      exact Prod.ext h (by change p.2+(p.2+q.2)=q.2;rw [←add_assoc,fibre_double,zero_add])⟩

private theorem undo {A : Type*} (e : Perm A) (p : A) : e⁻¹ (e p)=p := e.symm_apply_apply p

private theorem transport_orbit {e : Perm (Point d)} (he : e∈Subgroup.normalizer (fields d))
    {p q : Point d} (hp : p.1=q.1) : (e p).1=(e q).1 := by
  obtain ⟨n,hn,eq⟩ := (same_orbit p q).mpr hp
  apply (same_orbit _ _).mp
  refine ⟨_,(he n).mp hn,?_⟩
  simp only [Perm.mul_apply,undo,eq]

def linearColour (s : Colour) : Fibre ≃+ Fibre where
  toEquiv := rotateFibre s
  map_add' := move_add s

theorem normal_form (hd : 2≤d) {e : Perm (Point d)} (he : e∈Subgroup.normalizer (fields d)) :
    ∃ (b : Perm (Cube d)) (s : Colour) (t : Cube d → Fibre),
      (∀ x y z, b (x+y+z)=b x+b y+b z) ∧ e=pointForm b s t := by
  have part (x y : Cube d) (a c : Fibre) : x=y ↔ (e (x,a)).1=(e (y,c)).1 := by
    constructor
    · exact fun h => transport_orbit he (p:=(x,a)) (q:=(y,c)) h
    · intro h
      simpa only [undo] using transport_orbit ((Subgroup.normalizer (fields d)).inv_mem he) h
  obtain ⟨b,v,form⟩ := fibre_coordinates (0 : Fibre) e part
  choose s es using fun x => affine_fibre (v x)
  let g (x : Cube d) := linearColour (s x)
  have carries : Carries b g := by
    intro f hf
    obtain ⟨u,hu,eq⟩ := (he (shift f)).mp ⟨_,hf,rfl⟩
    refine ⟨u,hu,fun x => ?_⟩
    have c := Equiv.congr_fun eq (e (x,0))
    simp only [Perm.mul_apply,undo] at c
    simp only [shift_apply,zero_add,form] at c
    have val := congrArg Prod.snd c
    change v x (f x)=v x 0+u (b x) at val
    rw [es x (f x),add_comm] at val
    exact (add_left_cancel val).symm
  refine ⟨b,s 0,fun x => v x 0,affine_base carries hd,?_⟩
  ext ⟨x,a⟩ : 1
  rw [form]
  change (b x,v x a)=(b x,move (s 0) a+v x 0)
  congr 1
  rw [es x a]
  exact congrArg (·+v x 0) (DFunLike.congr_fun (common_linear_part carries hd x) a)

theorem form_normalizes (b : Perm (Cube d)) (s : Colour) (t : Cube d → Fibre)
    (hb : ∀ x y z,b (x+y+z)=b x+b y+b z) :
    pointForm b s t∈Subgroup.normalizer (fields d) := by
  apply Subgroup.mem_normalizer_fintype
  rintro _ ⟨f,hf,rfl⟩
  let u (y : Cube d) := move s (f (b.symm y))
  have back (x y z : Cube d) : b.symm (x+y+z)=b.symm x+b.symm y+b.symm z := by
    apply b.injective
    rw [b.apply_symm_apply,hb,b.apply_symm_apply,b.apply_symm_apply,b.apply_symm_apply]
  refine ⟨u,?_,?_⟩
  · intro x y z
    change move s (f (b.symm (x+y+z)))=_
    rw [back,show f (b.symm x+b.symm y+b.symm z)=_ from hf _ _ _,move_add,move_add]
  · let e := pointForm b s t
    apply Equiv.ext
    intro q
    obtain ⟨⟨x,z⟩,rfl⟩ := e.surjective q
    change (e*shift f*e⁻¹) (e (x,z))=shift u (e (x,z))
    simp only [Perm.mul_apply,undo,shift_apply]
    change (b x,move s (z+f x)+t x)=(b x,(move s z+t x)+move s (f (b.symm (b x))))
    rw [b.symm_apply_apply,move_add]
    congr 1
    ac_rfl

theorem mem_normalizer_iff (hd : 2≤d) (e : Perm (Point d)) :
    e∈Subgroup.normalizer (fields d) ↔ ∃ (b : Perm (Cube d)) (s : Colour) (t : Cube d → Fibre),
      (∀ x y z, b (x+y+z)=b x+b y+b z) ∧ e=pointForm b s t := by
  refine ⟨normal_form hd,?_⟩
  rintro ⟨b,s,t,h,rfl⟩
  exact form_normalizes b s t h

#print axioms mem_normalizer_iff
#print axioms same_orbit
#print axioms normal_form
end
end Erdos722.MotionNormalizer
