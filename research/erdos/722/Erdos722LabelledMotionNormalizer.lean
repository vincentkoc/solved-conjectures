import Erdos722AffineFieldNormalizer
import Erdos722LabelledTranslationSubgroups

/-! # The full normalizer on the points of a labelled Steiner quadruple system -/
namespace Erdos722.MotionNormalizer
open Equiv FourPoint LatinFillings MaximalMotions EditSpectrum IndexTwoMotions QuadSwitch PathTransport
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def gaugeChart (g : Gauge d) : Point d ≃ Point d where
  toFun p := (p.1,g p.1 p.2)
  invFun p := (p.1,(g p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

def labels (g : Gauge d) := (gaugeChart g).trans (fourLabels d)

theorem conjugate_shift (g : Gauge d) (f : Cube d → Fibre) :
    (labels g).permCongrHom (shift f)=labelledShift (fun x => g x (f x)) := by
  apply Equiv.ext
  intro q
  obtain ⟨⟨x,z⟩,rfl⟩ := (labels g).surjective q
  change (labels g) (shift f ((labels g).symm ((labels g) (x,z))))=
    (fourLabels d) (shift (fun y => g y (f y)) ((fourLabels d).symm ((fourLabels d) (x,g x z))))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,shift_apply,shift_apply]
  exact congrArg (fourLabels d) (Prod.ext rfl (map_add (g x) z (f x)))

theorem maximal_group_chart (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (n : Perm (Point d)) : (labels g).permCongrHom n ∈ automorphisms (design d hd (cosets g u)) ↔ n∈fields d := by
  rw [centre_points hd g u]
  constructor
  · rintro ⟨v,e⟩
    refine ⟨interpolate v,interpolate_affine v,(labels g).permCongrHom.injective ?_⟩
    exact e.symm.trans (conjugate_shift g (interpolate v)).symm
  · rintro ⟨f,hf,rfl⟩
    refine ⟨fun i => f (mark i),?_⟩
    rw [conjugate_shift]
    apply congrArg labelledShift
    funext x
    change g x (interpolate (fun i => f (mark i)) x)=g x (f x)
    rw [interpolate_unique f hf]

theorem transport_normalizer {A B : Type*} [Group A] [Group B] (m : A ≃* B)
    {S : Set A} {T : Set B} (h : ∀ a,m a∈T ↔ a∈S) (a : A) :
    m a∈Subgroup.normalizer T ↔ a∈Subgroup.normalizer S := by
  constructor
  · intro ha x
    have eq := ha (m x)
    rw [←map_mul,←map_inv,←map_mul] at eq
    exact (h x).symm.trans (eq.trans (h _))
  · intro ha y
    obtain ⟨x,rfl⟩ := m.surjective y
    rw [←map_mul,←map_inv,←map_mul]
    exact (h x).trans ((ha x).trans (h _).symm)

theorem labelled_normalizer (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (p : Perm (Fin (4*2^d))) :
    p∈Subgroup.normalizer (automorphisms (design d hd (cosets g u)) : Set _) ↔
      ∃ (b : Perm (Cube d)) (s : Colour) (t : Cube d → Fibre),
        (∀ x y z,b (x+y+z)=b x+b y+b z) ∧ p=(labels g).permCongrHom (pointForm b s t) := by
  obtain ⟨e,rfl⟩ := (labels g).permCongrHom.surjective p
  rw [transport_normalizer (labels g).permCongrHom (maximal_group_chart hd g u),mem_normalizer_iff (by omega)]
  constructor
  · rintro ⟨b,s,t,h,rfl⟩
    exact ⟨b,s,t,h,rfl⟩
  · rintro ⟨b,s,t,h,eq⟩
    exact ⟨b,s,t,h,(labels g).permCongrHom.injective eq⟩

#print axioms maximal_group_chart
#print axioms labelled_normalizer
end
end Erdos722.MotionNormalizer
