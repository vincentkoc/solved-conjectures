import Green51FanoPackingWidths
import Green51SubdivisionCutBound

/-! # Linear maps from cut patterns on seven rows -/

namespace Green51OddSubdivision
open Finset Green53ParityThreshold Green51RetractionBoundary Green51FanoLinePacking
open scoped Classical

theorem row_extend {s:ℕ} {I:Type*}
    (w : Slot J (2*s) → I → F) (form : I → V →ₗ[F] F)
    (rowSum : ∀ (j:J) i, (∑ a,w (j,a) i) = form i j) :
    ∃ L:G s →ₗ[F] (I → F), ∀ q,L (edge s q)=w q := by
  apply (Green51DirectionRelations.extend_iff (edge s) w).2
  intro S zero
  obtain ⟨split,base⟩ := (relation (fun j:J => (j:V)) _ S).mp zero
  funext i
  rw [split,sum_product,Finset.sum_apply]
  simp_rw [Finset.sum_apply,rowSum]
  rw [←map_sum,base,map_zero]
  rfl

theorem realize {s g : ℕ} (spec : Feasible (2*s+1) g) :
    ∃ L : G s →ₗ[F] (Fin g → F), ∀ x q,
      hammingDist (L (x+edge s q)) (fun i => 1+L x i) = 1 := by
  classical
  obtain ⟨label,form,parity⟩ := spec
  let e : Option (Fin (2*s)) ≃ Fin (2*s+1) := Fintype.equivOfCardEq (by simp [Fintype.card_option])
  let w (q : Slot J (2*s)) (i:Fin g) : F := 1+(if label q.1 (e q.2)=i then 1 else 0)
  have odd : ((2*s+1:ℕ):F)=1 := by push_cast;rw [show (2:F)=0 by decide,zero_mul,zero_add]
  have rowSum (j:J) (i:Fin g) : (∑ a,w (j,a) i) = form i j := by
    simp only [w,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_option,Fintype.card_fin,odd]
    rw [e.sum_comp (fun a => if label j a=i then (1:F) else 0),parity]
    rw [←add_assoc,show (1+1:F)=0 by decide,zero_add]
  obtain ⟨L,agree⟩ := row_extend w form rowSum
  refine ⟨L, fun x q => ?_⟩
  rw [map_add,agree,Green51OddWordPaths.one_errors]
  have same : ∀ a b:F, a+(1+b)=a ↔ b=1 := by decide
  have fl : univ.filter (fun i => (L x+w q) i=L x i) = {label q.1 (e q.2)} := by
    ext i
    change (i∈univ.filter (fun i => (L x) i+w q i=(L x) i)) ↔ i∈{label q.1 (e q.2)}
    simp only [mem_filter,mem_univ,true_and,w,same,mem_singleton]
    by_cases h : label q.1 (e q.2)=i
    · simp [h]
    · simp [h,Ne.symm h]
  rw [fl,card_singleton]

theorem folded_width (s : ℕ) :
    (∃ L : G s →ₗ[F] (Fin (width s) → F), ∀ x q,
        hammingDist (L (x+edge s q)) (fun i => 1+L x i) = 1) ∧
    ∀ g:ℕ, Odd g → (∃ w:G s → Fin g → F, ∀ x q,
        hammingDist (w (x+edge s q)) (fun i => 1+w x i) = 1) → g ≤ width s := by
  refine ⟨realize (width_feasible s),?_⟩
  rintro g od ⟨w,hw⟩
  apply (width_optimal s).2.2 g od
  simpa using target_bound s w (fun x q => (hw x q).le)
end Green51OddSubdivision

#print axioms Green51OddSubdivision.row_extend
#print axioms Green51OddSubdivision.realize
#print axioms Green51OddSubdivision.folded_width
