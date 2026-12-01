import Erdos722AffineQuadrangleFrames
import Erdos722CommonStarPackings

/-! The classical charts index the normalized binary forms with elliptic
coefficient product. The scalar change leaves their affine circle equations intact. -/
namespace Erdos722.EllipsePencil
open Finset InversivePacking OvoidSections
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable section

abbrev Chart (K : Type*) [Field K] [Fintype K] := Kˣ × ↥(coefficients K)

def weights (i : Chart K) : K×K := (i.2.val/(i.1:K),(i.1:K))

omit [CharP K 2] in
theorem weights_inj : Function.Injective (weights (K:=K)) := by
  rintro ⟨s,a⟩ ⟨t,b⟩ eq
  obtain ⟨f,st⟩ := Prod.mk.inj eq
  have e : s=t := Units.ext st
  subst t
  exact Prod.ext rfl (Subtype.ext ((div_left_inj' s.ne_zero).mp f))

theorem weights_range (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2) (w : K×K) :
    (∃ i : Chart K,weights i=w) ↔ w.1*w.2∈coefficients K := by
  constructor
  · rintro ⟨⟨s,a⟩,rfl⟩
    simp [weights]
  · intro hw
    have nz : w.2≠0 := by
      intro e
      obtain ⟨u,hu⟩ := (coefficient_member _).mp hw
      exact no_cube_root θ sq u (by simpa [coefficient,e] using hu)
    refine ⟨⟨Units.mk0 w.2 nz,⟨w.1*w.2,hw⟩⟩,?_⟩
    apply Prod.ext <;> simp [weights,nz]

def graph (i : Chart K) := pulled classicalNorm i.1 (representative i.2)

theorem graph_weights (i : Chart K) (x y : K) : graph i x y=(i.1:K)*form (weights i) x y := by
  rcases i with ⟨t,w⟩
  have h := representative_spec w
  simp only [coefficient] at h
  simp only [graph,pulled,classicalNorm,weights,form]
  field_simp
  rw [←h]
  ring_nf
  reduce_mod_char!

theorem graph_design (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2) (i : Chart K) :
    (design (graph i)).IsBlockDesign 3 (Fintype.card K+1) :=
  chart_design _ _ _ (companion_design θ sq)

theorem parameter_count (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2) (P : K×K → Prop) :
    (univ.filter (fun i : Chart K ↦ P (weights i))).card=
    (univ.filter (fun w : K×K ↦ w.1*w.2∈coefficients K ∧ P w)).card := by
  classical
  let f : Chart K ↪ K×K := ⟨weights,weights_inj⟩
  have eq : (univ.filter (fun i : Chart K ↦ P (weights i))).map f=
      univ.filter (fun w : K×K ↦ w.1*w.2∈coefficients K ∧ P w) := by
    ext w
    simp only [mem_map,mem_univ,mem_filter,true_and]
    constructor
    · rintro ⟨i,h,rfl⟩
      exact ⟨(weights_range θ sq _).mp ⟨i,rfl⟩,h⟩
    · rintro ⟨co,h⟩
      obtain ⟨i,rfl⟩ := (weights_range θ sq _).mpr co
      exact ⟨i,h,rfl⟩
  exact (card_map f).symm.trans (congrArg Finset.card eq)

#print axioms Chart
#print axioms weights
#print axioms weights_inj
#print axioms weights_range
#print axioms graph
#print axioms graph_weights
#print axioms graph_design
#print axioms parameter_count
end
end Erdos722.EllipsePencil
