import Erdos722BlockIndexedPointGroups
import Erdos722IndexFourDenominator
import Erdos722FourRowOrbitCount

/-! # Reachable, one-edit, and forbidden index-four groups at a maximal centre -/
namespace Erdos722.IndexFourMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def planeSet (hd : 3≤d) (a : AllFillings d) : Finset (Subgroup (Perm (Fin (4*2^d)))) :=
  (Set.toFinite {K : Subgroup (Perm (Fin (4*2^d))) | K≤automorphisms (design d hd a) ∧
    K.relIndex (automorphisms (design d hd a))=4}).toFinset

def reached (hd : 3≤d) (a : AllFillings d) := (planeSet hd a).filter fun K =>
  ∃ b : AllFillings d,automorphisms (design d hd a) ⊓ automorphisms (design d hd b)=K

theorem planes_as_parameters (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    planeSet hd (cosets g u)=allPlanes g := by
  ext K
  rw [all_planes_spec hd g u]
  simp [planeSet]

theorem concrete_census (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    let a := cosets g u
    let A := planeSet hd a
    let R := reached hd a
    let F := forbiddenFamily g
    let W := blockCuts g
    F⊆A \ R ∧ W⊆R ∧ R.card+F.card≤A.card ∧
    ∀ K∈W,∃ b : AllFillings d,(changed a b).card=1 ∧ automorphisms (design d hd b)=K := by
  let a := cosets g u
  let A := planeSet hd a
  let R := reached hd a
  have excluded : forbiddenFamily g⊆A \ R := by
    intro K hk
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
    have li := (mem_filter.mp hm).2
    have sur := frame_surjective li
    refine mem_sdiff.mpr ⟨?_,fun h => ?_⟩
    · change _∈planeSet hd (cosets g u)
      rw [planes_as_parameters,all_planes_spec hd g u]
      exact ⟨joint_inside hd g u _,joint_index hd g u _ sur⟩
    · obtain ⟨b,eq⟩ := (mem_filter.mp h).2
      exact joint_forbidden hd g u _ (rows_realized li) b eq
  have building (K) (hk : K∈blockCuts g) : K∈R ∧
      ∃ b : AllFillings d,(changed a b).card=1 ∧ automorphisms (design d hd b)=K := by
    obtain ⟨B,_,rfl⟩ := mem_image.mp hk
    obtain ⟨b,dist,eq⟩ := one_shear_edit hd g u B
    have sub := joint_inside hd g u (blockPair B)
    refine ⟨mem_filter.mpr ⟨?_,b,by rw [eq,inf_eq_right.mpr sub]⟩,b,dist,eq⟩
    change _∈planeSet hd (cosets g u)
    rw [planes_as_parameters,all_planes_spec hd g u]
    exact ⟨sub,joint_index hd g u _ (block_onto B)⟩
  have disjoint : Disjoint R (forbiddenFamily g) :=
    disjoint_left.mpr fun _ r f => (mem_sdiff.mp (excluded f)).2 r
  have plain : R⊆A := filter_subset _ _
  have union : R∪forbiddenFamily g⊆A := union_subset plain (fun _ h => (mem_sdiff.mp (excluded h)).1)
  refine ⟨excluded,fun K hk => (building K hk).1,?_,fun K hk => (building K hk).2⟩
  rw [←card_union_of_disjoint disjoint]
  exact card_le_card union

#print axioms planes_as_parameters
#print axioms concrete_census
end
end Erdos722.IndexFourMotions
