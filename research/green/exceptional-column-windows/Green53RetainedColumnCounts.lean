import Green53MaskedWalshRows
import Green53RetainedCharacterCoefficients

/-! # Incidences of the restricted rows used in the Gaussian comparison -/

open scoped Pointwise

namespace Green53ExceptionalColumns
open Finset Green53WalshSyndromeCounts Green53SparseFrameReadings
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def selected (S : I → Finset J) := (univ : Finset (I×J)).filter (fun e => e.2∈S e.1)

noncomputable def selected_rows (b : I → V J ≃ₗ[F] V J) (L:Finset J) (S : I → Finset J) :=
  (selected S).image (fun e => mask L (row (b e.1) e.2))

theorem selected_mem (b : I → V J ≃ₗ[F] V J) (L:Finset J) (S : I → Finset J) {i j} (hj:j∈S i) :
    mask L (row (b i) j)∈selected_rows b L S :=
  mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩

theorem selected_size (b : I → V J ≃ₗ[F] V J) (L:Finset J) (S : I → Finset J) :
    (selected_rows b L S).card≤Fintype.card I*Fintype.card J := by
  apply card_image_le.trans
  simpa only [Fintype.card_prod] using (card_le_univ (selected S))

theorem selected_nonzero (b : I → V J ≃ₗ[F] V J) (L:Finset J) (S : I → Finset J)
    (nz:∀ i,∀ j∈S i,mask L (row (b i) j)≠0) : 0∉selected_rows b L S := by
  intro h
  obtain ⟨e,he,eq⟩ := mem_image.mp h
  exact nz e.1 e.2 (mem_filter.mp he).2 eq

theorem selected_degree (b : I → V J ≃ₗ[F] V J) (L:Finset J) (S : I → Finset J)
    (D:ℕ) (bd:∀ j∈L, (univ.filter (fun e:I×J => b e.1 (Pi.single j 1) e.2≠0)).card≤D) :
    ∀ j,(active (selected_rows b L S) j).card≤D := by
  classical
  intro j
  by_cases hj:j∈L
  · let A := univ.filter (fun e:I×J => b e.1 (Pi.single j 1) e.2≠0)
    apply le_trans _ (bd j hj)
    apply (card_le_card (t:=A.image (fun e:I×J => mask L (row (b e.1) e.2))) _).trans card_image_le
    intro r hr
    obtain ⟨inR,one⟩ := mem_filter.mp hr
    obtain ⟨e,_,rfl⟩ := mem_image.mp inR
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,by simpa [mask,hj,row] using one⟩,rfl⟩
  · have empty : active (selected_rows b L S) j=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨inR,one⟩ := mem_filter.mp hr
      obtain ⟨e,_,rfl⟩ := mem_image.mp inR
      exact one (by simp [mask,hj])
    simp [empty]
end Green53ExceptionalColumns

#print axioms Green53ExceptionalColumns.selected
#print axioms Green53ExceptionalColumns.selected_rows
#print axioms Green53ExceptionalColumns.selected_mem
#print axioms Green53ExceptionalColumns.selected_size
#print axioms Green53ExceptionalColumns.selected_nonzero
#print axioms Green53ExceptionalColumns.selected_degree
