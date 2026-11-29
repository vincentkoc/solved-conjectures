import Green53CosetHammingReadings

/-! # Quantitative simultaneous pattern counts for aligned bases -/

open scoped Pointwise

namespace Green53AlignedBallPatterns
open Finset
open scoped Classical
variable {J I P : Type*} [Fintype J] [Fintype I] [Fintype P]

noncomputable def pattern_slab (b : I → (J → F) →ₗ[F] (J → F)) (c : I → J → F)
    (p : P → J → F) (r : ℕ) : Finset (J → F) :=
  univ.filter fun x => ∀ i v, central (Fintype.card J) r (hammingDist (b i (x+p v)) (c i))

theorem aligned_pattern_count (W : Submodule F (J → F)) (b : I → (J → F) →ₗ[F] (J → F))
    (π : I → Equiv.Perm J) (agree : ∀ i h, h∈W → ∀ j, b i h j=h (π i j))
    (c : I → J → F) (p : P → J → F) :
    2^Fintype.card J ≤ (Fintype.card J+1)^(2^(Fintype.card I*Fintype.card P))*
      (pattern_slab b c p (Fintype.card I*Fintype.card P+Module.finrank F ((J → F) ⧸ W))).card := by
  classical
  obtain ⟨a,reads⟩ := aligned_readings W b π agree c p
  letI := Fintype.ofFinite ((J → F) ⧸ W)
  have h := conditional_hamming W.mkQ W.mkQ_surjective a
  simp only [Fintype.card_prod] at h
  apply h.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  apply mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i v
  rw [reads]
  exact (mem_filter.mp hx).2 (i,v)

/-- Each erased point costs at most one translate per pattern label. -/
theorem damaged_starts (G : Finset (J → F)) (p : P → J → F) (T : Finset (J → F)) :
    G.card ≤ (G.filter (fun x => ∀ v, x+p v∉T)).card + Fintype.card P*T.card := by
  classical
  let B := univ.biUnion (fun v : P => T.image (fun y => y-p v))
  have inc : G ⊆ G.filter (fun x => ∀ v, x+p v∉T) ∪ B := by
    intro x hx
    by_cases ok : ∀ v, x+p v∉T
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,ok⟩)
    · push_neg at ok
      obtain ⟨v,hv⟩ := ok
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_univ _,mem_image.mpr ⟨x+p v,hv,by simp⟩⟩)
  have cap : B.card ≤ Fintype.card P*T.card := by
    calc
      _ ≤ ∑ v : P, (T.image (fun y => y-p v)).card := card_biUnion_le
      _ ≤ ∑ _v : P, T.card := sum_le_sum fun _ _ => card_image_le
      _ = _ := by simp
  exact (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add_left cap _))
end Green53AlignedBallPatterns

#print axioms Green53AlignedBallPatterns.pattern_slab
#print axioms Green53AlignedBallPatterns.aligned_pattern_count
#print axioms Green53AlignedBallPatterns.damaged_starts
