import Green51VerticalCoverCosts

/-! # Placing a minimum-cost cover in distinct fibres -/

namespace Green51FibreDefect
open Finset
open scoped Pointwise Classical
variable {G W : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G] [Fintype W]
theorem optimal_seed {R : Finset G} (zero : 0 ∈ R) :
    ∃ S, Good R S ∧ ∀ B, Good R B → B.card ≤ S.card := by
  classical
  let P := univ.filter (Good R)
  have nonempty : P.Nonempty := ⟨{0, 0}, mem_filter.mpr ⟨mem_univ _, pair_good zero zero⟩⟩
  obtain ⟨S, mem, largest⟩ := exists_max_image P card nonempty
  exact ⟨S, (mem_filter.mp mem).2, fun B h => largest _ (mem_filter.mpr ⟨mem_univ _, h⟩)⟩

theorem optimal_upper {R : Finset G} {S : W → Finset G} {M : ℕ} {C : Finset (Finset G)}
    (minimal : ∀ B, Cover R B → cost M C ≤ cost M B) (safe : ∀ w, Good R (S w))
    (hit : ∀ x ∈ R, ∃ w, x ∈ S w+S w) (cap : ∀ B, Good R B → B.card ≤ M) :
    (∑ w, (S w).card)+cost M C ≤ Fintype.card W*M := by
  classical
  let B := univ.image S
  have cov : Cover R B := by
    refine ⟨?_, fun x hx => ?_⟩
    · intro T hT
      obtain ⟨w, _, rfl⟩ := mem_image.mp hT
      exact safe w
    · obtain ⟨w, hw⟩ := hit x hx
      exact ⟨S w, mem_image_of_mem _ (mem_univ _), hw⟩
  have step : cost M C ≤ ∑ w, (M-(S w).card) :=
    (minimal _ cov).trans (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _))
  calc
    _ ≤ (∑ w, (S w).card)+∑ w, (M-(S w).card) := Nat.add_le_add_left step _
    _ = _ := by
      rw [← sum_add_distrib]
      simp [Nat.add_sub_of_le (cap _ (safe _)), Nat.mul_comm]

theorem place_cover {R T : Finset G} {C : Finset (Finset G)} (cov : Cover R C)
    (seed : Good R T) (fits : C.card ≤ Fintype.card W) (cap : ∀ S, Good R S → S.card ≤ T.card) :
    ∃ S : W → Finset G, (∀ w, Good R (S w)) ∧ (∀ x ∈ R, ∃ w, x ∈ S w+S w) ∧
      (∑ w, (S w).card)+cost T.card C = Fintype.card W*T.card := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := C) (β := W) (by simpa using fits)
  let S (w : W) : Finset G := if h : ∃ z : C, e z = w then h.choose.val else T
  have at_e (z : C) : S (e z) = z.val := by
    have h : ∃ u : C, e u = e z := ⟨z, rfl⟩
    exact (dif_pos h).trans (congrArg Subtype.val (e.injective h.choose_spec))
  have safe (w : W) : Good R (S w) := by
    unfold S
    split
    next h => exact cov.1 _ h.choose.property
    next _ => exact seed
  refine ⟨S, safe, fun x hx => ?_, ?_⟩
  · obtain ⟨B, hB, mem⟩ := cov.2 x hx
    exact ⟨e ⟨B, hB⟩, by simpa only [at_e] using mem⟩
  · let J := univ.image e
    have off (w : W) (hw : w ∉ J) : S w = T := dif_neg (fun ⟨z, hz⟩ => hw (mem_image.mpr ⟨z, mem_univ _, hz⟩))
    have eq : ∑ w, (T.card-(S w).card) = cost T.card C := by
      calc
        _ = ∑ w ∈ J, (T.card-(S w).card) := (sum_subset (subset_univ J) (fun w _ hw => by simp [off w hw])).symm
        _ = ∑ z : C, (T.card-z.val.card) := by rw [show J = univ.image e from rfl, sum_image e.injective.injOn]; simp_rw [at_e]
        _ = _ := by exact sum_attach C (fun B => T.card-B.card)
    rw [← eq, ← sum_add_distrib]
    simp [Nat.add_sub_of_le (cap _ (safe _)), Nat.mul_comm]
end Green51FibreDefect

#print axioms Green51FibreDefect.optimal_seed
#print axioms Green51FibreDefect.optimal_upper
#print axioms Green51FibreDefect.place_cover
