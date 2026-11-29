import Green53WalshFiniteCharacters
import Green53SparseFrameWeights
import Green53WalshCoordinateCharge

/-! # Distinct binary parity rows of arbitrary linear coordinate systems -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset Green53SparseFrameReadings
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def row (b : V J ≃ₗ[F] V J) (j : J) : V J := fun h => b (Pi.single h 1) j

theorem row_eval (b : V J ≃ₗ[F] V J) (x : V J) (j : J) : form (row b j) x=b x j := by
  classical
  rw [row_evaluation]
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk,rowSupport,sum_filter,row]
  apply sum_congr rfl
  intro h _
  rcases (show ∀ a:F,a=0 ∨ a=1 by decide) (b (Pi.single h 1) j) with z|o
  · simp [z]
  · simp [o]

theorem row_injective (b : V J ≃ₗ[F] V J) : Function.Injective (row b) := by
  classical
  intro j k eq
  by_contra diff
  let x := b.symm (Pi.single j 1)
  have h := congrArg (fun r => form r x) eq
  simpa [row_eval,x,Pi.single_apply,diff,Ne.symm diff] using h

theorem row_ne (b : V J ≃ₗ[F] V J) (j : J) : row b j≠0 := by
  intro zero
  have one := row_eval b (b.symm (fun _ => 1)) j
  rw [zero] at one
  simp [form] at one

noncomputable def rows (b : I → V J ≃ₗ[F] V J) : Finset (V J) :=
  (univ : Finset (I×J)).image (fun e => row (b e.1) e.2)

theorem rows_card (b : I → V J ≃ₗ[F] V J) :
    (rows b).card ≤ Fintype.card I*Fintype.card J := by
  simpa only [rows,card_univ,Fintype.card_prod] using (card_image_le (s:=(univ:Finset (I×J))) (f:=fun e => row (b e.1) e.2))

theorem rows_nonzero (b : I → V J ≃ₗ[F] V J) : 0∉rows b := by
  rintro zero
  obtain ⟨e,_,eq⟩ := mem_image.mp zero
  exact row_ne (b e.1) e.2 eq

theorem rows_incidence (b : I → V J ≃ₗ[F] V J) (j:J) :
    (active (rows b) j).card ≤ (univ.filter (fun e:I×J => b e.1 (Pi.single j 1) e.2≠0)).card := by
  classical
  let A := univ.filter (fun e:I×J => b e.1 (Pi.single j 1) e.2≠0)
  apply (card_le_card (t:=A.image (fun e:I×J => row (b e.1) e.2)) _).trans card_image_le
  intro r hr
  obtain ⟨inR,one⟩ := mem_filter.mp hr
  obtain ⟨e,_,rfl⟩ := mem_image.mp inR
  exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,one⟩,rfl⟩
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.row
#print axioms Green53WalshSyndromeCounts.row_eval
#print axioms Green53WalshSyndromeCounts.row_injective
#print axioms Green53WalshSyndromeCounts.row_ne
#print axioms Green53WalshSyndromeCounts.rows
#print axioms Green53WalshSyndromeCounts.rows_card
#print axioms Green53WalshSyndromeCounts.rows_nonzero
#print axioms Green53WalshSyndromeCounts.rows_incidence
