import Erdos478PerfectRootKernels
import Mathlib.GroupTheory.Commutator.Finite

/-! Solvable side information in a full product of symmetric groups can
restrict the signs, but leaves every compatible tuple of permutations. -/
namespace Erdos478.ParityResolved
open Equiv Subgroup Function
open scoped Classical
variable {I : Type*} [Fintype I] {Y : I → Type*} [∀ i,Fintype (Y i)] [∀ i,DecidableEq (Y i)]
variable {G B : Type*} [Group G] [Group B] [Group.IsSolvable B]

abbrev signature (Y : I → Type*) [∀ i,Fintype (Y i)] [∀ i,DecidableEq (Y i)] :
    ((i : I) → Perm (Y i)) →* (I → ℤˣ) :=
  MonoidHom.pi fun i ↦ Equiv.Perm.sign.comp (Pi.evalMonoidHom _ i)

theorem alternating_product_kernel (ρ : G →* ((i : I) → Perm (Y i))) (onto : Surjective ρ)
    (χ : G →* B) (five : ∀ i,5≤Nat.card (Y i)) :
    (signature Y).ker ≤ χ.ker.map ρ := by
  let P := Subgroup.pi Set.univ fun i ↦ alternatingGroup (Y i)
  have perfect : ⁅P,P⁆=P := by
    rw [show P=Subgroup.pi Set.univ (fun i ↦ alternatingGroup (Y i)) from rfl,
      Subgroup.commutator_pi_pi_of_finite]
    congr 1
    funext i
    exact commutator_alternatingGroup_eq_self (five i)
  have large : P≤(⊤ : Subgroup G).map ρ := by
    intro x _
    obtain ⟨g,rfl⟩ := onto x
    exact ⟨g,Subgroup.mem_top _,rfl⟩
  have stable := JointPoisson.perfect_image_kernel ⊤ ρ χ P perfect large
  rw [top_inf_eq] at stable
  intro x hx
  apply stable
  intro i _
  exact Equiv.Perm.mem_alternatingGroup.mpr (congrFun (show signature Y x=1 from hx) i)

/-- The realizable sign vectors over the identity of the side group. -/
def allowedSignSubgroup (ρ : G →* ((i : I) → Perm (Y i))) (χ : G →* B) : Subgroup (I → ℤˣ) :=
  χ.ker.map ((signature Y).comp ρ)

theorem matched_sign_lift (ρ : G →* ((i : I) → Perm (Y i))) (onto : Surjective ρ)
    (χ : G →* B) (five : ∀ i,5≤Nat.card (Y i)) (base : G) (π : (i : I) → Perm (Y i)) :
    (∃ g : G, χ g=χ base ∧ ρ g=π) ↔
      signature Y π*(signature Y (ρ base))⁻¹ ∈ allowedSignSubgroup ρ χ := by
  constructor
  · rintro ⟨g,h,rfl⟩
    exact ⟨g*base⁻¹,by change χ (g*base⁻¹)=1;rw [map_mul,map_inv,h,mul_inv_cancel],
      by simp⟩
  · rintro ⟨h,hh,hs⟩
    let g := h*base
    have side : χ g=χ base := by
      change χ (h*base)=χ base
      rw [map_mul,show χ h=1 from hh,one_mul]
    have sign : signature Y (ρ g)=signature Y π := by
      change signature Y (ρ (h*base))=signature Y π
      change signature Y (ρ h)=_ at hs
      rw [map_mul,map_mul,hs,inv_mul_cancel_right]
    have even : π*(ρ g)⁻¹∈(signature Y).ker := by
      change signature Y (π*(ρ g)⁻¹)=1
      rw [map_mul,map_inv,sign,mul_inv_cancel]
    obtain ⟨k,hk,he⟩ := alternating_product_kernel ρ onto χ five even
    refine ⟨k*g,?_,?_⟩
    · rw [map_mul,show χ k=1 from hk,one_mul,side]
    · rw [map_mul,he,inv_mul_cancel_right]

#print axioms signature
#print axioms alternating_product_kernel
#print axioms allowedSignSubgroup
#print axioms matched_sign_lift
end Erdos478.ParityResolved
