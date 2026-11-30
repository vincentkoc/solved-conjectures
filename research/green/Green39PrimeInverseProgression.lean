import Green39CyclicInverseInput
import Green39ProgressionErosion

/-! # The prime, nonsingleton case of the sparse cyclic inverse theorem -/

open Finset Green39ProgressionErosion
open scoped Classical Pointwise

namespace Green39PrimeInverseProgression

/-- The input is the cyclic Deshouillers–Freiman theorem formalized for Erdős 360.
Prime order rules out proper nontrivial subgroups. Four points rule out the
three-coset alternative. -/
theorem sparse : ∃ ξ : ℝ, 0 < ξ ∧ ∀ (p : ℕ) [NeZero p], p.Prime →
    ∀ B : Finset (ZMod p), 3 < B.card → (B.card:ℝ) ≤ ξ*p →
      25*(B+B).card ≤ 51*B.card → ∃ x d : ZMod p, d ≠ 0 ∧ ∃ L : ℕ,
        B ⊆ x +ᵥ interval d L ∧ L+B.card ≤ (B+B).card+1 := by
  obtain ⟨ξ,pos,_,inv⟩ := Green39CyclicInverseInput.inverse
  refine ⟨ξ,pos,?_⟩
  intro p inst hp B four thin dbl
  have ne : B.Nonempty := card_pos.mp (by omega)
  have real_dbl : ((B+B).card:ℝ) ≤ 2.04*B.card := by
    have h : 25*((B+B).card:ℝ) ≤ 51*B.card := by exact_mod_cast dbl
    linarith
  obtain ⟨H,proper,forms⟩ := inv p B ne thin real_dbl
  let : Fact (Nat.card (ZMod p)).Prime := ⟨by simpa [Nat.card_eq_fintype_card,ZMod.card] using hp⟩
  have bot := H.eq_bot_or_eq_top_of_prime_card.resolve_right proper
  subst H
  simp only [AddSubgroup.mem_bot, sub_eq_zero] at forms
  rcases forms with ⟨x,d,L,len,inside,bound⟩ | ⟨a,b,c,inside,_⟩ | ⟨x,inside⟩
  · have nz : d ≠ 0 := by
      rintro rfl
      have sub : B ⊆ {x} := by
        intro y hy
        obtain ⟨i,_,eq⟩ := inside y hy
        simpa using eq
      have := card_le_card sub
      simp at this
      omega
    refine ⟨x,d,nz,L,?_,?_⟩
    · intro y hy
      obtain ⟨i,hi,eq⟩ := inside y hy
      exact mem_vadd_finset.mpr ⟨i • d,mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩,
        by simpa [vadd_eq_add,nsmul_eq_mul] using eq.symm⟩
    · have h : ((L-1 : ℕ):ℝ) + B.card ≤ (B+B).card := by
        have b : ((L-1:ℕ):ℝ) ≤ (B+B).card-(B.card:ℝ) := by simpa using bound
        linarith
      have hc : L-1+B.card ≤ (B+B).card := by exact_mod_cast h
      omega
  · have sub : B ⊆ {a,b,c} := by intro y hy; simpa using inside y hy
    have up := card_le_card sub
    have h₁ := card_insert_le a ({b,c} : Finset (ZMod p))
    have h₂ := card_insert_le b ({c} : Finset (ZMod p))
    simp only [card_singleton] at h₂
    omega
  · have sub : B ⊆ {x} := by intro y hy; simpa using inside y hy
    have up := card_le_card sub
    simp at up
    omega

#print axioms sparse

end Green39PrimeInverseProgression
