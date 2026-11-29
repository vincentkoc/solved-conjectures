import Erdos722DirectedPairSubgroups
import Erdos722SimplePlaneMembership

/-! # The three disjoint families of reachable index-four point subgroups -/
namespace Erdos722.PlaneSpectrum
open Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
attribute [local irreducible] localPlanes

private theorem blind_mask {ψ : Word →+ ZMod 2} (h : BlindLine ψ) : Simple (mask ψ) := by
  obtain ⟨w,nz,off⟩ := h
  exact ⟨w,nz,fun j => (form_single (mask ψ) j w).symm.trans (by rw [form_mask];exact off j)⟩

theorem two_blind_simple (g : Gauge d) (L : Datum d →+ Fibre) (onto : Function.Surjective L)
    {B C : Block d} {ψ χ : Word →+ ZMod 2} (b : BlindLine ψ) (c : BlindLine χ)
    (both : ∀ x,L x=0 ↔ ψ (restriction B x)=0 ∧ χ (restriction C x)=0) :
    jointCut g L∈simpleFamily g := by
  let m := pullMask B (mask ψ)
  let n := pullMask C (mask χ)
  have ker : L.ker=(twoForms (m,n)).ker := by
    apply SetLike.ext
    intro x
    change L x=0 ↔ (form m x,form n x)=(0,0)
    simp only [m,n,form_pull,form_mask,AddMonoidHom.comp_apply,Prod.mk.injEq,both]
  have sur := (quotient_index _).mp (ker ▸ (quotient_index _).mpr onto)
  have mn := (forms_onto _).mp sur
  exact mem_image.mpr ⟨(m,n),mem_filter.mpr ⟨mn,(pull_simple ..).mpr (blind_mask b),(pull_simple ..).mpr (blind_mask c)⟩,
    (joint_iff_ker ..).mpr ker.symm⟩

theorem realize_local_code (P : Word →+ Fibre) (onto : Function.Surjective P) (cut : LocalCut P) :
    ∃ p∈localRealized,localKernel p=P.ker := by
  obtain ⟨p,hp,eq⟩ := canonical_presentation P onto
  obtain ⟨q,period⟩ := (local_cut_iff P onto).mpr cut
  have sur := ordered_onto ((mem_localPlanes _).mp hp)
  have good := necessary_cut q _ sur (fun x => (period x).trans (SetLike.ext_iff.mp eq.symm x))
  exact ⟨p,mem_filter.mpr ⟨hp,(allowed_iff ..).mpr good⟩,eq⟩

theorem reached_partition (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    reached hd (cosets g u)=detectedFamily g ∪ cycleFamily g ∪ simpleFamily g := by
  apply Subset.antisymm
  · intro K hk
    have idx := (mem_filter.mp hk).1
    rw [planes_as_parameters] at idx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp idx
    let L := twoForms m
    have onto := (forms_onto _).mpr hm
    rcases (reachable_iff_certificate hd g u L onto).mp hk with ⟨B,P,ps,pc,atB⟩|⟨B,C,_,ψ,χ,b,c,e⟩
    · obtain ⟨⟨a,b⟩,hab,eq⟩ := realize_local_code P ps pc
      have atL : P.comp (restriction B)=L := AddMonoidHom.ext atB
      have loc : localPoints g B (a,b)=jointCut g L := (joint_iff_ker ..).mpr
        ((congrArg (fun H : AddSubgroup Word => H.comap (restriction B)) eq).trans (congrArg AddMonoidHom.ker atL))
      change jointCut g L∈_
      rw [←loc]
      obtain ⟨pl,allow⟩ := mem_filter.mp hab
      have ord := (mem_localPlanes _).mp pl
      rcases local_types a b ord allow with det|simp|⟨i,j,ne,h⟩
      · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(B,(a,b)),mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨hab,det⟩⟩,rfl⟩))
      · exact mem_union_right _ ((local_two_iff g B ord).mpr simp)
      · rw [h,cycle_as_local hd g u B ne]
        have inj := Subtype.val_injective.comp (siteOrder d B).injective
        exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨((siteOrder d B i).val,(siteOrder d B j).val),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,inj.ne ne⟩,rfl⟩))
    · exact mem_union_right _ (two_blind_simple g L onto b c e)
  · exact union_subset (union_subset (detected_count hd g u).2 (cycle_count hd g u).2) (simple_family_reached hd g u)

theorem simple_disjoint (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    Disjoint (detectedFamily g ∪ cycleFamily g) (simpleFamily g) := by
  apply disjoint_left.mpr
  intro K h k
  rcases mem_union.mp h with h|h
  · obtain ⟨⟨B,⟨a,b⟩⟩,mem,rfl⟩ := mem_image.mp h
    obtain ⟨real,det⟩ := mem_filter.mp (mem_product.mp mem).2
    obtain ⟨pl,allow⟩ := mem_filter.mp real
    have ord := (mem_localPlanes _).mp pl
    have no := (types_separate a b ord allow).1 det
    exact Bool.noConfusion (no.symm.trans ((local_two_iff g B ord).mp k))
  · obtain ⟨⟨x,y⟩,mem,rfl⟩ := mem_image.mp h
    obtain ⟨B,i,j,ne,rfl,rfl⟩ := label_pair hd (mem_offDiag.mp mem).2.2
    rw [←cycle_as_local hd g u B ne] at k
    obtain ⟨ord,allow⟩ := cycle_membership i j ne
    have no := ((types_separate _ _ ord allow).2 ⟨i,j,ne,rfl⟩).2
    exact Bool.noConfusion (no.symm.trans ((local_two_iff g B ord).mp k))

theorem partition_count (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    (reached hd (cosets g u)).card=60*Fintype.card (Block d)+2^d*(2^d-1)+(simpleFamily g).card := by
  rw [reached_partition hd g u,card_union_of_disjoint (simple_disjoint hd g u),
    card_union_of_disjoint (detector_cycle_disjoint hd g),(detected_count hd g u).1,(cycle_count hd g u).1]

#print axioms reached_partition
#print axioms partition_count
end
end Erdos722.PlaneSpectrum