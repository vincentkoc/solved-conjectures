import MinModulusCyclicLinearDeficit
import MinModulusSmallSaturation
import MinModulusOrderThreeDifference
/-! Strictness and an additive correction in the original cyclic modulus. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking
variable {N : ℕ} [NeZero N]

theorem original_deficit {A : Finset (ZMod N)} (v : IsValidMod A)
    {a b : ZMod N} (ha : a∈A) (hb : b∈A) (order : addOrderOf (b-a)=3) :
    (A.card-2)+6*2^(A.card-2) ≤ 5+2*N ∧
    (5 ≤ A.card → 3*2^(A.card-2) < N) := by
  classical
  let d := b-a
  let H := AddSubgroup.zmultiples d
  let Q := G N ⧸ H
  letI : Fintype Q := Fintype.ofFinite _
  let φ : G N →+ Q := QuotientAddGroup.mk' H
  have surj : Function.Surjective φ := QuotientAddGroup.mk'_surjective H
  letI : IsAddCyclic Q := isAddCyclic_of_surjective φ surj
  have three : kernelSize φ=3 := by
    rw [kernel_card,show φ.ker=H from QuotientAddGroup.ker_mk' H,Nat.card_zmultiples,order]
  have hd : φ d=0 := by
    apply AddMonoidHom.mem_ker.mp
    rw [show φ.ker=H from QuotientAddGroup.ker_mk' H]
    exact AddSubgroup.mem_zmultiples _
  let S := shifted A a
  have ds : d∈S := mem_image.mpr ⟨b,hb,rfl⟩
  have sz : S.card=A.card := shift_card A a
  have size := size_eq φ surj
  rw [three] at size
  have L := linear_deficit (shift_valid v a) (zero_mem ha) ds order φ hd three
  rw [sz] at L
  refine ⟨by omega,?_⟩
  intro five
  have coarse := difference_bound v ha hb order
  by_contra! small
  have equal : Fintype.card Q=2^(A.card-2) := by omega
  have dn : d≠0 := by intro h;change addOrderOf d=3 at order;rw [h,addOrderOf_zero] at order;omega
  have sub : ({d} : Finset (G N))⊆S.erase 0 := singleton_subset_iff.mpr (mem_erase.mpr ⟨dn,ds⟩)
  have ec : (exterior S {d}).card=A.card-2 := by
    rw [exterior,card_sdiff_of_subset sub,card_erase_of_mem (zero_mem ha),sz,card_singleton]
    omega
  have cap := saturation_small (shift_valid v a) (zero_mem ha) ds order φ hd three (by rw [ec];exact equal)
  have eight : 2^3 ≤ 2^(A.card-2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

#print axioms Arxiv.«2607.08366».SubgroupPacking.original_deficit
end Arxiv.«2607.08366».SubgroupPacking
