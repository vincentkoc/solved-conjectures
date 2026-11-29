import Erdos722DistinctLocalPlaneKernels

/-! # Of the 651 index-four subgroups of the binary word space, exactly 208 are Latin period groups -/
namespace Erdos722.PlaneSpectrum
open Finset FourPoint IndexTwoMotions IndexFourMotions LatinFillings
open scoped Classical
noncomputable section
set_option maxRecDepth 20000
attribute [local irreducible] localPlanes

theorem canonical_presentation (P : Word →+ Fibre) (onto : Function.Surjective P) :
    ∃ m∈localPlanes,(matrix m.1 m.2).ker=P.ker := by
  let a := pack (mask ((AddMonoidHom.fst _ _).comp P))
  let b := pack (mask ((AddMonoidHom.snd _ _).comp P))
  have eq : matrix a b=P := by
    simp only [a,b,matrix,unpack_pack,form_mask]
    rfl
  have sur : Function.Surjective (matrix a b) := eq ▸ onto
  obtain ⟨an,bn,ab⟩ := (matrix_onto ..).mp sur
  obtain ⟨r,s,ord,same⟩ := normalize_codes a b an bn ab
  exact ⟨(r,s),(mem_localPlanes _).mpr ord,((kernel_iff_triple sur (ordered_onto ord)).mpr same).symm.trans (congrArg AddMonoidHom.ker eq)⟩

def wordKernels : Finset (AddSubgroup Word) := (Set.toFinite {K : AddSubgroup Word | K.index=4}).toFinset
def latinKernels := wordKernels.filter fun K => ∃ q : Quasigroup,periods q=K

theorem local_index {a b : CharCode} (ord : ordered a b) : (matrix a b).ker.index=4 := by
  rw [AddSubgroup.index_ker,(matrix a b).range_eq_top.mpr (ordered_onto ord),
    Nat.card_congr (AddSubgroup.topEquiv (G:=Fibre)).toEquiv]
  simp [Fibre]

def localKernel (m : CharCode×CharCode) := (matrix m.1 m.2).ker

theorem word_census : wordKernels=localPlanes.image localKernel ∧ latinKernels=localRealized.image localKernel := by
  let f := localKernel
  have eqf (m : CharCode×CharCode) : f m=(matrix m.1 m.2).ker := rfl
  have full : wordKernels=localPlanes.image f := by
    ext K
    change K∈(Set.toFinite _).toFinset ↔ _
    rw [Set.Finite.mem_toFinset]
    constructor
    · intro idx
      obtain ⟨F,onto,cut⟩ := quotient_plane K idx
      obtain ⟨m,mem,eq⟩ := canonical_presentation F onto
      exact mem_image.mpr ⟨m,mem,(eqf m).trans (eq.trans (SetLike.ext cut))⟩
    · intro m
      obtain ⟨⟨a,b⟩,inside,rfl⟩ := mem_image.mp m
      change (f (a,b)).index=4
      rw [eqf]
      exact local_index ((mem_localPlanes _).mp inside)
  refine ⟨full,?_⟩
  ext K
  constructor
  · intro hit
    obtain ⟨sub,⟨q,eq⟩⟩ := mem_filter.mp hit
    rw [full] at sub
    obtain ⟨m,mem,rfl⟩ := mem_image.mp sub
    have kernel : ∀ x,Period q x ↔ matrix m.1 m.2 x=0 := SetLike.ext_iff.mp (eq.trans (eqf m))
    have allowed' := (allowed_iff ..).mpr (necessary_cut q _ (ordered_onto ((mem_localPlanes _).mp mem)) kernel)
    exact mem_image.mpr ⟨m,mem_filter.mpr ⟨mem,allowed'⟩,rfl⟩
  · intro hit
    obtain ⟨m,mem,rfl⟩ := mem_image.mp hit
    obtain ⟨m',ok⟩ := mem_filter.mp mem
    obtain ⟨q,cut⟩ := (local_cut_iff _ (ordered_onto ((mem_localPlanes _).mp m'))).mpr ((allowed_iff ..).mp ok)
    exact mem_filter.mpr ⟨full ▸ mem_image_of_mem f m',q,(SetLike.ext cut).trans (eqf m).symm⟩

theorem exact_local_numbers : wordKernels.card=651 ∧ latinKernels.card=208 := by
  obtain ⟨allK,latin⟩ := word_census
  have inj : Set.InjOn localKernel localPlanes := distinct_local_kernels
  have sub : localRealized⊆localPlanes := filter_subset ..
  rw [allK,latin,card_image_of_injOn inj,card_image_of_injOn (inj.mono sub)]
  exact local_census

#print axioms canonical_presentation
#print axioms exact_local_numbers
end
end Erdos722.PlaneSpectrum
