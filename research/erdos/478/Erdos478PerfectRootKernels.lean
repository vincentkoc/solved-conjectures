import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.Solvable

/-! A solvable observation cannot remove a perfect subgroup of an image. -/

namespace Erdos478.JointPoisson
open Group Equiv Subgroup

theorem perfect_image_kernel {G B Q : Type*} [Group G] [Group B] [Group Q] [Group.IsSolvable B]
    (H : Subgroup G) (ρ : G →* Q) (χ : G →* B) (P : Subgroup Q) (perfect : ⁅P,P⁆=P)
    (large : P≤H.map ρ) : P≤(H ⊓ χ.ker).map ρ := by
  let π := ρ.comp H.subtype
  have stage (j : ℕ) : P≤(derivedSeries H j).map π := by
    induction j with
    | zero =>
      intro x hx
      obtain ⟨g,hg,he⟩ := large hx
      exact ⟨⟨g,hg⟩,by simp,he⟩
    | succ j ih =>
      rw [derivedSeries_succ,Subgroup.map_commutator]
      exact perfect ▸ (commutator_mono ih ih)
  obtain ⟨n,hn⟩ := (Group.IsSolvable.solvable (G:=B))
  intro x hx
  obtain ⟨u,hu,he⟩ := stage n hx
  have hh : (χ.comp H.subtype) u ∈ derivedSeries B n :=
    map_derivedSeries_le_derivedSeries (χ.comp H.subtype) n (show _ ∈ (derivedSeries H n).map _ from ⟨u,hu,rfl⟩)
  rw [hn,mem_bot] at hh
  exact ⟨u.val,⟨u.prop,hh⟩,he⟩

/-- The alternating part of degree at least five survives any solvable
side observation, with no auxiliary derangement or affine obstruction. -/
theorem alternating_image_kernel {G B Y : Type*} [Group G] [Group B] [Group.IsSolvable B] [Fintype Y] [DecidableEq Y]
    (H : Subgroup G) (ρ : G →* Perm Y) (χ : G →* B) (five : 5≤Nat.card Y)
    (large : alternatingGroup Y≤H.map ρ) : alternatingGroup Y≤(H ⊓ χ.ker).map ρ :=
  perfect_image_kernel H ρ χ _ (commutator_alternatingGroup_eq_self five) large

#print axioms perfect_image_kernel
#print axioms alternating_image_kernel
end Erdos478.JointPoisson
