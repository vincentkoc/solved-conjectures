import Green57SubgroupFibreAverages

/-! Every subgroup generator extends to a generator on the ambient group. -/

namespace Green57SubgroupBaseExtension

open Green57 Green57PairKernelExtensions Green57SubgroupFibreAverages Green57SubgroupKernelCoordinates

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable (H : AddSubgroup G) [Fintype H] [DecidableEq H]

theorem extend_base {φ : H → ℂ} (hp : φ ∈ baseΦ H) :
    ∃ ψ ∈ baseΦ G, ∀ g : H, ψ g = φ g := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := hp
  refine ⟨_, ⟨liftLeft H a, liftOutside H b, liftRight H c, ?_, ?_, ?_, rfl⟩, ?_⟩
  · exact fun p => ha _
  · exact fun p => hb _
  · exact fun p => hc _
  · exact restricted_lift H a b c

theorem extend_restricted {φ : H → ℂ} (hp : φ ∈ baseΦ' H) :
    ∃ ψ ∈ baseΦ' G, ∀ g : H, ψ g = φ g := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := hp
  refine ⟨_, ⟨liftLeft H a, liftOutside H b, fun s => c (sumInside H s), ?_, ?_, ?_, rfl⟩, ?_⟩
  · exact fun p => ha _
  · exact fun p => hb _
  · exact fun s => hc _
  · intro g
    have eq : liftRight H (fun p => c (p.1+p.2)) = fun p => c (sumInside H (p.1+p.2)) :=
      funext (lift_sum H c)
    rw [← eq]
    exact restricted_lift H a b _ g

end Green57SubgroupBaseExtension

#print axioms Green57SubgroupBaseExtension.extend_base
#print axioms Green57SubgroupBaseExtension.extend_restricted
