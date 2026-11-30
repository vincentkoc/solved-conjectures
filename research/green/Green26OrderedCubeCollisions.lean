import Green26MixedCubeEnergy

/-! # Ordered additive collisions of two cube images -/

open Finset Green26TernaryDifferenceWeights Green26RowKernelGeometry Green26MixedCubeEnergy
open scoped Classical

namespace Green26OrderedCubeCollisions

section Group
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def corners (A : Finset G) (v : G) := A.filter (fun x => x+v ∈ A)

/-- Group ordered collisions by their common difference. -/
theorem by_difference (A B : Finset G) :
    A.addEnergy B = ∑ v, #(corners A v) * #(corners B v) := by
  unfold Finset.addEnergy
  rw [card_eq_sum_card_fiberwise (t := univ)
    (f := fun p : (G × G) × G × G => p.1.1 - p.1.2) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro v _
  rw [← card_product]
  apply card_bij' (fun p _ => (p.1.2,p.2.1))
    (fun p _ => ((p.1+v,p.1),p.2,p.2+v))
  · rintro ⟨⟨a,c⟩,b,d⟩ h
    simp only [mem_product,mem_filter] at h ⊢
    obtain ⟨⟨⟨⟨ha,hc⟩,hb,hd⟩,he⟩,rfl⟩ := h
    have hd' : b+(a-c) = d := calc
      _ = (a+b)-c := by abel
      _ = (c+d)-c := congrArg (· - c) he
      _ = d := by abel
    simpa [corners,hd',add_sub_cancel_left] using
      (show (c ∈ A ∧ c+(a-c) ∈ A) ∧ b ∈ B ∧ b+(a-c) ∈ B from
        ⟨⟨hc,by simpa using ha⟩,hb,hd' ▸ hd⟩)
  · rintro ⟨x,y⟩ h
    simp only [corners,mem_product,mem_filter] at h ⊢
    exact ⟨⟨⟨⟨h.1.2,h.1.1⟩,h.2.1,h.2.2⟩,by abel⟩,by abel⟩
  · rintro ⟨⟨a,c⟩,b,d⟩ h
    simp only [mem_filter] at h
    obtain ⟨⟨_,he⟩,rfl⟩ := h
    have hd : b+(a-c) = d := calc
      _ = (a+b)-c := by abel
      _ = (c+d)-c := congrArg (· - c) he
      _ = d := by abel
    simp [hd]
  · intros; rfl

end Group

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def standard (ι : Type*) [Fintype ι] : Finset (ι → F) :=
  univ.filter (fun x => ∀ i, x i = 0 ∨ x i = 1)

noncomputable def cube (φ : Frame ι) : Finset (ι → F) := (standard ι).map φ.toEquiv.toEmbedding

omit [DecidableEq ι] in
theorem mem_cube (φ : Frame ι) (x : ι → F) : x ∈ cube φ ↔ φ.symm x ∈ standard ι := by
  simp [cube]

omit [DecidableEq ι] in
theorem corner_card (φ : Frame ι) (v : ι → F) :
    #(corners (cube φ) v) = weight (φ.symm v) := by
  calc
    _ = #(corners (standard ι) (φ.symm v)) := by
      apply card_equiv φ.symm.toEquiv
      intro x
      simp [corners,mem_cube]
    _ = _ := by
      convert! difference_count (φ.symm v) using 2
      ext x
      simp [corners,standard]

theorem physical_energy (φ ψ : Frame ι) :
    (cube φ).addEnergy (cube ψ) = energy (φ.trans ψ.symm) := by
  rw [by_difference]
  simp_rw [corner_card]
  symm
  convert! φ.toEquiv.sum_comp (fun v => weight (φ.symm v) * weight (ψ.symm v)) using 1
  simp [energy]

end Green26OrderedCubeCollisions

#print axioms Green26OrderedCubeCollisions.by_difference
#print axioms Green26OrderedCubeCollisions.mem_cube
#print axioms Green26OrderedCubeCollisions.corner_card
#print axioms Green26OrderedCubeCollisions.physical_energy
