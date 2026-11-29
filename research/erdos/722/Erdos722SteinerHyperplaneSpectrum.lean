import Erdos722ExactPointGroupCuts
import Erdos722MaximalFillingParameters

/-! # The index-two point-group spectrum of maximal fixed-path Steiner quadruple systems -/
namespace Erdos722.IndexTwoMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

/-- The two finite sets consist of actual subgroups of the same full symmetric group.
Every reachable intersection is already the full group of a one-table neighbour. -/
theorem maximal_hyperplane_spectrum (hd : 3≤d) (a : AllFillings d)
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1)) :
    ∃ all reachable : Finset (Subgroup (Perm (Fin (4*2^d)))),
      all.card=4^(d+1)-1 ∧ reachable.card=3*(2^(d+1)-1) ∧
      (∀ K,K∈all ↔ K≤automorphisms (design d hd a) ∧ K.relIndex (automorphisms (design d hd a))=2) ∧
      (∀ K,K∈reachable ↔ K∈all ∧ ∃ b : AllFillings d,
        automorphisms (design d hd a) ⊓ automorphisms (design d hd b)=K) ∧
      (∀ K,K∈reachable ↔ K∈all ∧ ∃ b : AllFillings d,(changed a b).card=1 ∧
        (design d hd b).IsBlockDesign 3 4 ∧ (binaryIncidence (design d hd b)).rank+(d+1)=4*2^d ∧
        automorphisms (design d hd b)=K) := by
  obtain ⟨g,_,pres⟩ := maximal_group_gauge hd a maximal
  obtain ⟨u,rfl⟩ := filling_from_gauge (pathArray d hd) a g fun t => (pres t).mpr
  obtain ⟨n,k⟩ := point_cut_counts g
  refine ⟨allCuts g,reachableCuts g,n,k,allCuts_spec hd g u,reachable_spec hd g u,fun K => ?_⟩
  rw [reachable_one_edit hd g u]
  constructor
  · rintro ⟨h,b,dist,eq⟩
    exact ⟨h,b,dist,(design_rank d hd b).1,(design_rank d hd b).2,eq⟩
  · rintro ⟨h,b,dist,_,_,eq⟩
    exact ⟨h,b,dist,eq⟩

theorem maximal_centres_exist (hd : 3≤d) : ∃ a : AllFillings d,(design d hd a).IsBlockDesign 3 4 ∧
    Nat.card (automorphisms (design d hd a))=4^(d+1) := by
  let g : Gauge d := fun _ => AddEquiv.refl _
  exact ⟨cosets g 0,(design_rank d hd _).1,coset_group_order hd g 0⟩

/-- Exact fraction of the centre's hyperplanes attainable by any filling is
three divided by two to the power d+1 plus one. -/
theorem reachable_fraction (g : Gauge d) :
    (reachableCuts g).card*(2^(d+1)+1)=3*(allCuts g).card := by
  obtain ⟨all,att⟩ := point_cut_counts g
  rw [all,att,show 4=2^2 by decide,←pow_mul,Nat.mul_comm 2 (d+1),pow_mul]
  have h : 0<2^(d+1) := by positivity
  generalize 2^(d+1)=n at *
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  simp only [Nat.succ_sub_one]
  rw [Nat.succ_eq_add_one]
  have e : (k+1)^2=k^2+2*k+1 := by ring
  rw [e,Nat.add_sub_cancel]
  ring

#print axioms maximal_hyperplane_spectrum
#print axioms maximal_centres_exist
#print axioms reachable_fraction
end
end Erdos722.IndexTwoMotions
