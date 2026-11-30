import Mathlib

/-! A transposition supported in one factor fills the kernel of a symmetric subdirect product. -/
namespace CunninghamChain.JonesJointFields
open Equiv Equiv.Perm Subgroup
noncomputable section

theorem full_product_of_private_swap {G H V : Type*} [Group G] [Group H] [Finite V] [DecidableEq V]
    (f : G →* Perm V) (h : G →* H) (onto : Function.Surjective f) (oh : Function.Surjective h)
    {g : G} (one : h g=1) (sw : (f g).IsSwap) : Function.Surjective (f.prod h) := by
  let N := h.ker.map f
  have norm : N.Normal := h.normal_ker.map f onto
  have mem : f g∈N := ⟨g,one,rfl⟩
  have all : N=⊤ := by
    apply top_unique
    rw [←closure_isSwap,Subgroup.closure_le]
    intro z hz
    obtain ⟨a,b,ne,e⟩ := sw
    obtain ⟨c,d,nd,rfl⟩ := hz
    obtain ⟨w,hw⟩ := isConj_iff.mp (isConj_swap ne nd)
    rw [←hw,←e]
    exact norm.conj_mem _ mem _
  rintro ⟨a,b⟩
  obtain ⟨v,hv⟩ := oh b
  have lift : a*(f v)⁻¹∈N := all ▸ Subgroup.mem_top _
  obtain ⟨u,hu,fu⟩ := lift
  refine ⟨u*v,Prod.ext ?_ ?_⟩
  · change f (u*v)=a
    rw [map_mul,fu,inv_mul_cancel_right]
  · change h (u*v)=b
    rw [map_mul,show h u=1 from hu,hv,one_mul]

#print axioms full_product_of_private_swap
end
end CunninghamChain.JonesJointFields
