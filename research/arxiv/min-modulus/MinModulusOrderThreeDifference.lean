import MinModulusCrowdedCosets
/-! Original cyclic-modulus criterion from the additive order of a difference. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking
variable {N : ℕ} [NeZero N]

theorem kernel_card {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K] (φ : G N →+ K) :
    kernelSize φ=Nat.card φ.ker := by
  classical
  change kernelSize φ=Nat.card {x : G N // x ∈ φ.ker}
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold kernelSize
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and,AddMonoidHom.mem_ker]

theorem difference_bound {A : Finset (G N)} (v : IsValidMod A)
    {a b : G N} (ha : a∈A) (hb : b∈A) (order : addOrderOf (b-a)=3) :
    3*2^(A.card-2) ≤ N := by
  classical
  let H := AddSubgroup.zmultiples (b-a)
  let Q := G N ⧸ H
  letI : Fintype Q := Fintype.ofFinite _
  let φ : G N →+ Q := QuotientAddGroup.mk' H
  have three : kernelSize φ=3 := by
    rw [kernel_card,show φ.ker=H from QuotientAddGroup.ker_mk' H,Nat.card_zmultiples,order]
  have equal : φ a=φ b := by
    have zero : φ (b-a)=0 := by
      apply AddMonoidHom.mem_ker.mp
      rw [show φ.ker=H from QuotientAddGroup.ker_mk' H]
      exact AddSubgroup.mem_zmultiples _
    exact (sub_eq_zero.mp (by simpa only [map_sub] using zero)).symm
  have ne : a≠b := by rintro rfl;simp at order
  exact order_three_fiber v φ (QuotientAddGroup.mk'_surjective H) three ha hb ne equal

theorem canonical_exclusion {A : Finset (ZMod N)} (small : N < 3*2^(A.card-2))
    {a b : ZMod N} (ha : a∈A) (hb : b∈A) (order : addOrderOf (b-a)=3) :
    ¬ IsValidMod A := fun v => (not_lt_of_ge (difference_bound v ha hb order)) small

theorem source_target : (type_of% @min_modulus) ↔
    ∀ n M : ℕ,2 ≤ n → 0 < M → M < minModulus n →
      ∀ A : Finset (ZMod M),A.card=n → ¬ IsValidMod A := Iff.rfl

#print axioms Arxiv.«2607.08366».SubgroupPacking.kernel_card
#print axioms Arxiv.«2607.08366».SubgroupPacking.difference_bound
#print axioms Arxiv.«2607.08366».SubgroupPacking.canonical_exclusion
#print axioms Arxiv.«2607.08366».SubgroupPacking.source_target
end Arxiv.«2607.08366».SubgroupPacking
