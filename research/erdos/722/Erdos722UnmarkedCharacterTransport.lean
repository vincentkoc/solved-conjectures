import Erdos722SlopeCharacterClasses

/-! # Unmarked permutation equivalence transports all evaluation classes -/
namespace Erdos722.MotionNormalizer
open Equiv Finset FourPoint LatinFillings MaximalMotions EditSpectrum IndexTwoMotions QuadSwitch PathTransport
  SlopeEdits DiagonalPeriods ThreeColourRows
noncomputable section
variable {d : ℕ}

def Conjugates {A : Type*} (e : Perm A) (S T : Set (Perm A)) : Prop :=
  ∀ p,p∈S ↔ e*p*e⁻¹∈T

def WordChange (W Z : RowSpace d) (b : Perm (Cube d)) (s : Cube d → Colour) : Prop :=
  (∀ v,Annihilates v W → ∃ w,Annihilates w Z ∧ ∀ x,interpolate w (b x)=move (s x) (interpolate v x)) ∧
  (∀ w,Annihilates w Z → ∃ v,Annihilates v W ∧ ∀ x,interpolate w (b x)=move (s x) (interpolate v x))

private theorem row_orbit (W : RowSpace d) (p q : Point d) : (∃ n∈rowFields W,n p=q) ↔ p.1=q.1 := by
  constructor
  · rintro ⟨_,⟨v,_,rfl⟩,h⟩
    simpa only [shift_apply] using congrArg Prod.fst h
  · intro h
    let a := p.2+q.2
    refine ⟨shift (fun _ => a),⟨fun _ => a,by simp [Annihilates,constants_zero],
      congrArg shift (funext fun x => (interpolate_const a x).symm)⟩,?_⟩
    rw [shift_apply]
    exact Prod.ext h (by change p.2+(p.2+q.2)=q.2;rw [←add_assoc,fibre_double,zero_add])

theorem row_conjugator {W Z : RowSpace d} {e : Perm (Point d)} (h : Conjugates e (rowFields W) (rowFields Z)) :
    ∃ b s,WordChange W Z b s := by
  let m := MulAut.conj e
  have comm (p : Perm (Point d)) (q : Point d) : m p (e q)=e (p q) := by
    change e (p (e.symm (e q)))=_
    rw [e.symm_apply_apply]
  have orbit (p q : Point d) :
      (∃ n∈rowFields W,n p=q) ↔ ∃ n∈rowFields Z,n (e p)=e q := by
    constructor
    · rintro ⟨n,hn,k⟩
      exact ⟨m n,(h n).mp hn,(comm n p).trans (congrArg e k)⟩
    · rintro ⟨n,hn,k⟩
      obtain ⟨n,rfl⟩ := m.surjective n
      exact ⟨n,(h n).mpr hn,e.injective ((comm n p).symm.trans k)⟩
  obtain ⟨b,v,form⟩ := fibre_coordinates (0 : Fibre) e fun x y a c =>
    (row_orbit W (x,a) (y,c)).symm.trans ((orbit _ _).trans (row_orbit Z _ _))
  choose s hs using fun x => affine_fibre (v x)
  have changeAt (f g : Datum d) (eq : m (shift (interpolate f))=shift (interpolate g)) (x : Cube d) :
      interpolate g (b x)=move (s x) (interpolate f x) := by
    have k := comm (shift (interpolate f)) (x,0)
    rw [eq] at k
    simp only [shift_apply,zero_add,form] at k
    have dst := congrArg Prod.snd k
    change v x 0+interpolate g (b x)=v x (interpolate f x) at dst
    rw [hs x (interpolate f x),add_comm] at dst
    exact add_right_cancel dst
  refine ⟨b,s,?_,?_⟩
  · intro f hf
    obtain ⟨g,hg,eq⟩ := (h _).mp (show shift (interpolate f)∈rowFields W from ⟨f,hf,rfl⟩)
    exact ⟨g,hg,changeAt f g eq⟩
  · intro g hg
    obtain ⟨p,hp⟩ := m.surjective (shift (interpolate g))
    obtain ⟨f,hf,rfl⟩ := (h p).mpr (show m p∈rowFields Z from ⟨g,hg,hp⟩)
    exact ⟨f,hf,changeAt f g hp⟩

theorem same_value_transport {W Z : RowSpace d} {b s} (h : WordChange W Z b s)
    (x : Cube d) (i : Fin 3) (y : Cube d) (j : Fin 3) :
    SameValue W x i y j ↔ SameValue Z (b x) (dualColour (s x) i) (b y) (dualColour (s y) j) := by
  have val {f g : Datum d} (eq : ∀ x,interpolate g (b x)=move (s x) (interpolate f x)) (x i) :
      value g (b x) (dualColour (s x) i)=value f x i := by rw [value,eq,dual_apply];rfl
  constructor
  · intro c g hg
    obtain ⟨f,hf,eq⟩ := h.2 g hg
    rw [val eq,val eq,c f hf]
  · intro c f hf
    obtain ⟨g,hg,eq⟩ := h.1 f hf
    rw [←val eq,←val eq,c g hg]

#print axioms row_conjugator
#print axioms same_value_transport
end
end Erdos722.MotionNormalizer
