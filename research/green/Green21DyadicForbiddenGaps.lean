import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Colour valuation levels to separate a finite set of differences -/

namespace Green21DyadicForbiddenGaps

open Finset

theorem finite_levels (D : Finset ℕ) (r : ℕ) :
    ∃ c : ℕ → Fin (D.card+1), ∀ u v : ℕ, u<v → v<r → v-u∈D → c u≠c v := by
  induction r with
  | zero => exact ⟨fun _ => 0,by omega⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    classical
    let used := D.image fun d => f (n-d)
    obtain ⟨fresh,hfresh⟩ : ∃ a, a∉used := by
      by_contra! all
      have full : used=univ := eq_univ_of_forall all
      have card : used.card≤D.card := card_image_le
      rw [full,card_univ,Fintype.card_fin] at card
      omega
    refine ⟨Function.update f n fresh,?_⟩
    intro u v huv hv hd
    have un : u ≠ n := by omega
    rw [Function.update_of_ne un]
    by_cases e : v=n
    · subst v
      rw [Function.update_self]
      intro eq
      apply hfresh
      exact mem_image.mpr ⟨n-u,hd,by rwa [Nat.sub_sub_self (by omega : u≤n)]⟩
    · rw [Function.update_of_ne e]
      exact hf u v huv (by omega) hd

def differences (S : Finset ℕ) : Finset ℕ :=
  (S.product S).image fun p => p.1-p.2

theorem card_differences (S : Finset ℕ) : (differences S).card≤S.card^2 := by
  simpa [differences,card_product,pow_two] using
    (card_image_le (s := S.product S) (f := fun p : ℕ×ℕ => p.1-p.2))

theorem separate (S : Finset ℕ) (r : ℕ) :
    ∃ c : ℕ → Fin ((differences S).card+1), ∀ u v a b : ℕ,
    u<r → v<r → a∈S → b∈S → c u=c v → u+a=v+b → u=v := by
  obtain ⟨c,h⟩ := finite_levels (differences S) r
  refine ⟨c,?_⟩
  intro u v a b hu hv ha hb col total
  rcases lt_trichotomy u v with lt|eq|gt
  · exfalso
    apply h u v lt hv _ col
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,by dsimp; omega⟩
  · exact eq
  · exfalso
    apply h v u gt hu _ col.symm
    exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hb,ha⟩,by dsimp; omega⟩

end Green21DyadicForbiddenGaps

#print axioms Green21DyadicForbiddenGaps.separate
