import Erdos722ExceptionalEditSubgroups
import Erdos722TwoIncidentTableEdits

/-! # The first and second edit shells at a maximal four-fibre quadruple system -/
namespace Erdos722.EditRadius
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions RigidityDistance PlaneSpectrum
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

set_option maxRecDepth 20000
attribute [local irreducible] localPlanes

theorem plane_mem (hd : 3≤d) (a : AllFillings d) (K : Subgroup (Perm (Fin (4*2^d)))) :
    K∈planeSet hd a ↔ K≤automorphisms (design d hd a) ∧ K.relIndex (automorphisms (design d hd a))=4 := by
  simp [planeSet]

def ball (hd : 3≤d) (a : AllFillings d) (r : ℕ) := (planeSet hd a).filter (Within hd a r)

theorem ball_zero (hd : 3≤d) (a : AllFillings d) : ball hd a 0=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro K h
  obtain ⟨p,b,z,eq⟩ := mem_filter.mp h
  have empty := card_eq_zero.mp (Nat.le_zero.mp z)
  have same : a=b := by
    funext B
    by_contra c
    have mem := (mem_changed (B:=B)).mpr c
    rw [empty] at mem
    exact notMem_empty _ mem
  subst b
  rw [←eq] at p
  have idx : (automorphisms (design d hd a)).relIndex (automorphisms (design d hd a))=4 := ((plane_mem hd a _).mp p).2
  simp at idx

theorem within_reached (hd : 3≤d) (a : AllFillings d) (r : ℕ) : ball hd a r⊆reached hd a := by
  intro K h
  obtain ⟨p,b,_,eq⟩ := mem_filter.mp h
  have sub : K≤automorphisms (design d hd a) := ((plane_mem hd a _).mp p).1
  exact mem_filter.mpr ⟨p,b,by rw [eq,inf_eq_right.mpr sub]⟩

theorem local_families_one (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    {K : Subgroup (Perm (Fin (4*2^d)))} (hk : K∈detectedFamily g ∪ cycleFamily g) : Within hd (cosets g u) 1 K := by
  rcases mem_union.mp hk with h|h
  · obtain ⟨⟨B,p⟩,bp,rfl⟩ := mem_image.mp h
    obtain ⟨_,sur,localCut,_⟩ := detector_spec (mem_product.mp bp).2
    exact one_table hd g u B _ sur localCut
  · obtain ⟨⟨x,y⟩,xy,rfl⟩ := mem_image.mp h
    obtain ⟨B,i,j,ne,rfl,rfl⟩ := label_pair hd (mem_offDiag.mp xy).2.2
    rw [←cycle_as_local hd g u B ne]
    obtain ⟨ord,allow⟩ := cycle_membership i j ne
    exact one_table hd g u B _ (ordered_onto ord) ((allowed_iff ..).mp allow)

theorem gauge_shells (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    let a := cosets g u
    ball hd a 2=reached hd a ∧ ball hd a 2 \ ball hd a 1=badFamily g := by
  let a := cosets g u
  have bound {K} (h : K∈reached hd a) : Within hd a 2 K := by
    rw [reached_partition hd g u] at h
    rcases mem_union.mp h with loc|sp
    · obtain ⟨b,le,id⟩ := local_families_one hd g u loc
      exact ⟨b,le.trans (by decide),id⟩
    · obtain ⟨⟨m,n⟩,pair,rfl⟩ := mem_image.mp sp
      obtain ⟨mn,sm,sn⟩ := mem_filter.mp pair
      exact two_tables hd g u mn sm sn
  have eq : ball hd a 2=reached hd a := Subset.antisymm (within_reached hd a 2)
    (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,bound h⟩)
  refine ⟨eq,?_⟩
  rw [show ball hd (cosets g u) 2=reached hd a from eq]
  ext K
  rw [mem_sdiff,simple_bad_iff hd g u]
  constructor
  · rintro ⟨hit,no⟩
    have out : ¬Within hd a 1 K := fun w => no (mem_filter.mpr ⟨(mem_filter.mp hit).1,w⟩)
    rw [reached_partition hd g u] at hit
    exact ⟨(mem_union.mp hit).resolve_left (fun loc => out (local_families_one hd g u loc)),out⟩
  · rintro ⟨sp,no⟩
    exact ⟨simple_family_reached hd g u sp,fun h => no (mem_filter.mp h).2⟩

#print axioms ball_zero
#print axioms within_reached
#print axioms gauge_shells
end
end Erdos722.EditRadius
