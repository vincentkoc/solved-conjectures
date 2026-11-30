import MinModulusDenseSubgroupPacking
/-! A dense internal slice leaves distinct projected subset sums, and a bijection at saturation. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking
variable {N : ℕ} [NeZero N]
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem exterior_injective {A B : Finset (G N)} (v : IsValidMod A) (ha : 0∈A) (sub : B ⊆ A.erase 0)
    (φ : G N →+ K) (inside : ∀ b∈B,φ b=0) (dense : kernelSize φ < 2*2^B.card) :
    Function.Injective (fun t : (exterior A B).powerset => φ (subsetSum t.val)) := by
  intro s t eq
  have H := fiber_bound v ha sub φ inside (φ (subsetSum t.val))
  have cap : (fiber φ (exterior A B) (φ (subsetSum t.val))).card ≤ 1 := by
    by_contra! no
    have bad := Nat.mul_le_mul_left (2^B.card) (show 2 ≤ (fiber φ (exterior A B) (φ (subsetSum t.val))).card by omega)
    rw [Nat.mul_comm (2^B.card) 2] at bad
    omega
  exact Subtype.ext (Finset.card_le_one.mp cap s.val (mem_filter.mpr ⟨s.property,eq⟩) t.val (mem_filter.mpr ⟨t.property,rfl⟩))

theorem saturated_basis {A B : Finset (G N)} (v : IsValidMod A) (ha : 0∈A) (sub : B ⊆ A.erase 0)
    (φ : G N →+ K) (inside : ∀ b∈B,φ b=0) (dense : kernelSize φ < 2*2^B.card)
    (full : Fintype.card K=2^(exterior A B).card) :
    Function.Bijective (fun t : (exterior A B).powerset => φ (subsetSum t.val)) := by
  have I := exterior_injective v ha sub φ inside dense
  refine ⟨I,?_⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr ?_ |>.2
  exact ⟨I,by rw [Fintype.card_coe,card_powerset,full]⟩

#print axioms Arxiv.«2607.08366».SubgroupPacking.exterior_injective
#print axioms Arxiv.«2607.08366».SubgroupPacking.saturated_basis
end Arxiv.«2607.08366».SubgroupPacking
