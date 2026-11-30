import Green39TruncatedConvolution

/-!
# A partially intersecting translate in a prime cyclic group

Cauchy–Davenport forces a translate meeting a proper set without being contained in it.
-/

open Finset
open scoped Pointwise

namespace Green39PartialTranslate

theorem exists_partial {p : ℕ} (hp : p.Prime) (A B : Finset (ZMod p))
    (a : A.Nonempty) (small : A.card < p) (b : 1 < B.card) :
    ∃ e : ZMod p, 0 < (A ∩ (e +ᵥ B)).card ∧ (A ∩ (e +ᵥ B)).card < B.card := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨b₀, hb₀⟩ := card_pos.mp (show 0 < B.card by omega)
  have bn : (-B).Nonempty := ⟨-b₀, by simpa⟩
  have cd := ZMod.cauchy_davenport hp a bn
  rw [card_neg] at cd
  by_contra! hn
  have subset : (b₀ +ᵥ (A + -B)) ⊆ A := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_vadd_finset.mp hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp he
    have nv : -v ∈ B := by simpa using hv
    have ov : u ∈ A ∩ ((u+v) +ᵥ B) := mem_inter.mpr ⟨hu, by
      apply mem_vadd_finset.mpr
      exact ⟨-v, nv, by simp [vadd_eq_add]⟩⟩
    have full := hn (u+v) (card_pos.mpr ⟨u,ov⟩)
    have eq : A ∩ ((u+v) +ᵥ B) = (u+v) +ᵥ B :=
      eq_of_subset_of_card_le inter_subset_right (by simpa using full)
    have inside : (u+v) +ᵥ B ⊆ A := eq ▸ inter_subset_left
    apply inside
    exact mem_vadd_finset.mpr ⟨b₀, hb₀, by simp [vadd_eq_add, add_comm]⟩
  have bound := card_le_card subset
  rw [card_vadd_finset] at bound
  omega

#print axioms exists_partial

end Green39PartialTranslate
