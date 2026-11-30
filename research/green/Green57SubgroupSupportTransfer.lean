import Green57RestrictedKernelBodies

/-! A coefficient vector on a subgroup extends by zero without changing either support value. -/

namespace Green57SubgroupSupportTransfer

open Green57 Green57RestrictedKernelBodies

variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)

noncomputable def zeroExtend (a : H → ℂ) (x : G) : ℂ := by
  classical
  exact if h : x ∈ H then a ⟨x,h⟩ else 0

variable [Fintype G] [fH : Fintype H]

theorem eval (a : H → ℂ) (φ : G → ℂ) :
    functional G (zeroExtend H a) φ = functional H a (restrict H φ) := by
  classical
  unfold functional
  apply congrArg Complex.re
  rw [Subsingleton.elim fH (Subtype.fintype (fun x : G => x ∈ (H : Set G)))]
  exact Finset.sum_congr_set (H : Set G) (fun x => zeroExtend H a x * φ x)
    (fun x => a x * restrict H φ x) (fun x hx => by change x ∈ H at hx; simp [zeroExtend, hx, restrict])
    (fun x hx => by change x ∉ H at hx; simp [zeroExtend, hx])

theorem support_image (a : H → ℂ) (S : Set (G → ℂ)) :
    supportFn G (zeroExtend H a) S = supportFn H a (restrict H '' S) := by
  unfold supportFn
  apply congrArg sSup
  rw [Set.image_image]
  exact congrArg (fun f : (G → ℂ) → ℝ => f '' S) (funext (eval H a))

theorem full_value (a : H → ℂ) :
    supportFn G (zeroExtend H a) (Φ G) = supportFn H a (Φ H) := by
  classical
  rw [support_image, image_full]

theorem restricted_value (a : H → ℂ) :
    supportFn G (zeroExtend H a) (Φ' G) = supportFn H a (Φ' H) := by
  classical
  rw [support_image, image_restricted]

theorem strict_gap (a : H → ℂ) (gap : supportFn H a (Φ' H) < supportFn H a (Φ H)) :
    supportFn G (zeroExtend H a) (Φ' G) < supportFn G (zeroExtend H a) (Φ G) := by
  rwa [restricted_value, full_value]

end Green57SubgroupSupportTransfer

#print axioms Green57SubgroupSupportTransfer.zeroExtend
#print axioms Green57SubgroupSupportTransfer.eval
#print axioms Green57SubgroupSupportTransfer.support_image
#print axioms Green57SubgroupSupportTransfer.full_value
#print axioms Green57SubgroupSupportTransfer.restricted_value
#print axioms Green57SubgroupSupportTransfer.strict_gap
