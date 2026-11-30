import Green39TripleCatalogue
import Green39FixedTemplateTails

/-! # A finite bound for small triple sets among all translate covers -/

open Finset Real Green39TripleCatalogue Green39CatalogueTails
open Green39FixedTemplateTails Green39IndependentSliceProbability Green39SliceExtensions
open scoped Classical Pointwise

namespace Green39UnrestrictedCoverBound

variable {G : Type*} [Fintype G] [AddCommGroup G]

def smallTripleCover (m : ℕ) (A : Finset G) : Prop :=
  ∃ T : Finset G, A+T=univ ∧ ((T+T)-T).card ≤ m

theorem finite_bound {k s h m : ℕ} (sp : 0 < s) (sk : s ≤ k) (square : k*k ≤ Fintype.card G)
    (cost : m ≤ h*s) (room : k+m < Fintype.card G) :
    chance (smallTripleCover (G:=G) m) k ≤
      (((h+1)*(s+1)*(Fintype.card G)^(h+s) : ℕ) : ℝ) *
      exp (-(Green39FixedTemplateTails.floor (Fintype.card G) k m)^2/(2*(k:ℝ)*(m:ℝ)^2)) := by
  classical
  let I := catalogue (G:=G) s h m
  let E := exp (-(Green39FixedTemplateTails.floor (Fintype.card G) k m)^2/(2*(k:ℝ)*(m:ℝ)^2))
  have sub : good (smallTripleCover (G:=G) m) k ⊆ good (fun A => ∃ B ∈ I, A+B=univ) k := by
    intro A hA
    obtain ⟨ac,T,cover,tc⟩ := mem_good.mp hA
    have bound := card_add_le (s:=A) (t:=T)
    rw [cover,card_univ,ac] at bound
    have kt : k ≤ T.card := by
      by_contra! bad
      exact (not_lt_of_ge (square.trans bound)) (Nat.mul_lt_mul_of_pos_left bad (by omega))
    exact mem_good.mpr ⟨ac,contains_cover A T sp (sk.trans kt) tc cost cover⟩
  calc
    _ ≤ chance (fun A => ∃ B ∈ I, A+B=univ) k := by
      unfold chance
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast card_le_card sub
    _ ≤ ∑ B ∈ I, chance (fun A => A+B=univ) k := chance_catalogue I _ k
    _ ≤ ∑ _B ∈ I, E := by
      refine sum_le_sum fun B hb => cover_tail B ?_ room
      exact (mem_filter.mp hb).2
    _ = (I.card:ℝ)*E := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cat_size (G:=G) s h m) (exp_nonneg _)

#print axioms finite_bound

end Green39UnrestrictedCoverBound
