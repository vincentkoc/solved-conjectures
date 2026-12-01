import Green9FourTermProgressions

/-! # A ten-point planar four-term-progression-free seed and its powers -/

open Green9FourTermProgressions

namespace Green9TwoParabolaProducts

def seed : Finset (Word (Fin 2)) :=
  Finset.univ.filter fun x ↦ x 1 = (x 0) ^ 2 ∨ x 1 = (x 0) ^ 2 + 1

theorem seed_card : seed.card = 10 := by decide +kernel

theorem seed_free : (seed : Set (Word (Fin 2))).IsAPOfLengthFree 4 := by
  apply (free_iff _).2
  decide +kernel

def packed {k : ℕ} (w : Fin k → Word (Fin 2)) : Word (Fin (k * 2)) :=
  fun i ↦ w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem packed_apply {k : ℕ} (w : Fin k → Word (Fin 2)) (i : Fin k) (j : Fin 2) :
    packed w (finProdFinEquiv (i, j)) = w i j := by simp [packed]

theorem packed_injective {k : ℕ} : Function.Injective (packed (k := k)) := by
  intro u v e
  funext i j
  simpa only [packed_apply] using congrFun e (finProdFinEquiv (i, j))

def power (k : ℕ) : Finset (Word (Fin (k * 2))) :=
  (Fintype.piFinset (fun _ : Fin k ↦ seed)).map ⟨packed, packed_injective⟩

theorem power_card (k : ℕ) : (power k).card = 10^k := by simp [power, Fintype.card_piFinset, seed_card]

theorem projection {k : ℕ} {w : Word (Fin (k * 2))} (hw : w ∈ power k) (i : Fin k) :
    (fun j ↦ w (finProdFinEquiv (i, j))) ∈ seed := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
  simpa [packed_apply] using Fintype.mem_piFinset.mp hv i

theorem power_free (k : ℕ) : (power k : Set (Word (Fin (k * 2)))).IsAPOfLengthFree 4 := by
  apply (free_iff _).2
  intro a v hv ht
  obtain ⟨i, j, h⟩ : ∃ i j, v (finProdFinEquiv (i, j)) ≠ 0 := by
    by_contra! h
    apply hv
    funext l
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective l
    exact h i j
  have hn : (fun q ↦ v (finProdFinEquiv (i, q))) ≠ 0 := fun he ↦ h (congrFun he j)
  apply (free_iff _).mp seed_free (fun q ↦ a (finProdFinEquiv (i, q))) _ hn
  intro t
  exact projection (ht t) i

theorem canonical_lower (k : ℕ) :
    10^k ≤ (Finset.univ : Finset (𝔽₅ (k * 2))).maxAPFreeCard 4 := by
  classical
  rw [← power_card k]
  apply Finset.le_sup (f := Finset.card)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), power_free k⟩

end Green9TwoParabolaProducts
