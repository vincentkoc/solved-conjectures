import CunninghamJonesCubicSignQuotient

/-! A sign supported at one coordinate isolates a cubic rotation in that coordinate. -/
namespace CunninghamChain.JonesCubicShifts
noncomputable section
variable {ι G : Type*} [Fintype ι] [Group G] [DecidableEq ι]

set_option maxRecDepth 20000 in
private theorem local_laws : ∀ u v : S3, parity (v^2)=1 ∧
    (parity u=1 → u*v^2*u⁻¹*(v^2)⁻¹=1) ∧
    (parity u≠1 → u*v^2*u⁻¹*(v^2)⁻¹=v^2) := by decide +kernel

theorem single_rotation (f : G →* (ι → S3)) (onto : Function.Surjective (signs f))
    (i : ι) (exc : ∃ v : G,(f v i)^2≠1) (w : S3) (hw : parity w=1) :
    Pi.mulSingle i w ∈ f.range := by
  obtain ⟨v,vn⟩ := exc
  obtain ⟨u,hu⟩ := onto (Pi.mulSingle i (-1))
  let z := (f v i)^2
  have nz : z≠1 := vn
  have ev : parity z=1 := (local_laws 1 (f v i)).1
  have gen : Pi.mulSingle i z ∈ f.range := by
    refine ⟨u*v^2*u⁻¹*(v^2)⁻¹,?_⟩
    funext j
    have sign : parity (f u j)= (Pi.mulSingle i (-1) : ι → ℤˣ) j := congrFun hu j
    simp only [map_mul,map_pow,map_inv,Pi.mul_apply,Pi.inv_apply,Pi.pow_apply]
    by_cases same : j=i
    · subst j
      rw [Pi.mulSingle_eq_same] at sign ⊢
      exact (local_laws _ _).2.2 (sign ▸ (by decide : (-1:ℤˣ)≠1))
    · rw [Pi.mulSingle_eq_of_ne same] at sign ⊢
      exact (local_laws _ _).2.1 sign
  rcases nontrivial_even_generates z w ev nz hw with rfl|rfl|rfl
  · simp
  · exact gen
  · rw [Pi.mulSingle_inv];exact f.range.inv_mem gen

theorem full_cubic_action (f : G →* (ι → S3)) (inj : Function.Injective f)
    (power : 2^Fintype.card ι ∣ Nat.card G) (exc : ∀ i,∃ v : G,(f v i)^2≠1) :
    Function.Bijective f := by
  have onto := signs_surjective f inj power
  have normal : Subgroup.pi Set.univ (fun _ : ι => alternatingGroup (Fin 3)) ≤ f.range := by
    apply Subgroup.pi_le_iff.mpr
    intro i x hx
    obtain ⟨w,hw,rfl⟩ := hx
    exact single_rotation f onto i (exc i) w (Equiv.Perm.mem_alternatingGroup.mp hw)
  refine ⟨inj,fun y => ?_⟩
  obtain ⟨g,hg⟩ := onto (fun i => parity (y i))
  have rem : y*(f g)⁻¹ ∈ Subgroup.pi Set.univ (fun _ : ι => alternatingGroup (Fin 3)) := by
    intro i _
    apply Equiv.Perm.mem_alternatingGroup.mpr
    have eq : parity (f g i)=parity (y i) := congrFun hg i
    simp [eq]
  change y ∈ f.range
  have hit := f.range.mul_mem (normal rem) (show f g ∈ f.range from ⟨g,rfl⟩)
  simpa using hit

#print axioms single_rotation
#print axioms full_cubic_action
end
end CunninghamChain.JonesCubicShifts
