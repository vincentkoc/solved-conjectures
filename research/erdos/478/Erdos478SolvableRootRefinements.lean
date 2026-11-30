import Erdos478CommutatorPointTransport

/-! Successive abelian quotients preserve the two root orbits of a
certified nonaffine prime-degree action, even when their orders involve the prime. -/
namespace Erdos478.SolvableConditioning
open Equiv Function Finset PrimeDifferences
open scoped Classical commutatorElement
noncomputable section
variable {G I Y B : Type*} [Group G] [Group I] [Finite I] [Fintype Y] [Group B]
variable {l : ℕ} [Fact l.Prime]

theorem paired_at_refinement (π : G →* I) (onto : Surjective π) (ρ : I →* Perm Y)
    (faith : Injective ρ) (size : Fintype.card Y=l) (three : 2<l)
    (nonaff : ∀ e : ZMod l ≃ Y, ¬∀ g,∃ a b : ZMod l,∀ x,e.symm (ρ g (e x))=a*x+b)
    (H J : Subgroup G) [J.Normal] (pairs : paired (ρ.comp π) H)
    (closed : ∀ u∈H,∀ v∈H, ⁅u,v⁆ ∈ J) : paired (ρ.comp π) J := by
  intro a b c d pattern
  have moves := commutator_transport (ρ.comp π) H J pairs (by omega) closed
  by_cases ab : a=b
  · subst b
    obtain rfl := pattern.mp rfl
    obtain ⟨g,hg,h⟩ := moves a c
    exact ⟨g,hg,h,h⟩
  let N := J.map π
  let : N.Normal := (inferInstance : J.Normal).map π onto
  have dv : l ∣ Nat.card N := size ▸ divides_transitive_image π ρ J moves a
  obtain ⟨u,hu,hv⟩ := normal_pair_transitive ρ faith size N dv nonaff ab (fun e => ab (pattern.mpr e))
  obtain ⟨g,hg,eg⟩ := Subgroup.mem_map.mp u.property
  exact ⟨g,hg,by simpa only [MonoidHom.comp_apply,eg] using hu,
    by simpa only [MonoidHom.comp_apply,eg] using hv⟩

def layer (H : Subgroup G) (χ : G →* B) (j : ℕ) :=
  H ⊓ (derivedSeries B j).comap χ

theorem paired_solvable_kernel [Group.IsSolvable B] (π : G →* I) (onto : Surjective π)
    (ρ : I →* Perm Y) (faith : Injective ρ) (size : Fintype.card Y=l) (three : 2<l)
    (nonaff : ∀ e : ZMod l ≃ Y, ¬∀ g,∃ a b : ZMod l,∀ x,e.symm (ρ g (e x))=a*x+b)
    (H : Subgroup G) [H.Normal] (pairs : paired (ρ.comp π) H) (χ : G →* B) :
    paired (ρ.comp π) (H ⊓ χ.ker) := by
  have all (j : ℕ) : paired (ρ.comp π) (layer H χ j) := by
    induction j with
    | zero => simpa [layer] using pairs
    | succ j ih =>
      let : (derivedSeries B (j+1)).Normal := derivedSeries_normal B _
      let : (layer H χ (j+1)).Normal := Subgroup.normal_inf_normal H _
      apply paired_at_refinement π onto ρ faith size three nonaff (layer H χ j) _ ih
      intro u hu v hv
      refine ⟨?_,?_⟩
      · exact H.mul_mem (H.mul_mem (H.mul_mem hu.1 hv.1) (H.inv_mem hu.1)) (H.inv_mem hv.1)
      · change χ ⁅u,v⁆ ∈ ⁅derivedSeries B j,derivedSeries B j⁆
        rw [map_commutatorElement]
        exact Subgroup.commutator_mem_commutator hu.2 hv.2
  obtain ⟨j,hj⟩ := Group.IsSolvable.solvable (G:=B)
  simpa [layer,hj,MonoidHom.ker] using all j

#print axioms paired_at_refinement
#print axioms layer
#print axioms paired_solvable_kernel
end
end Erdos478.SolvableConditioning
