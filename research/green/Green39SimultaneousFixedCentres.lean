import Green39SimultaneousAbelianBlocks
import Green39NetCoverProbability

/-! # A fixed covering template with inexpensive repeated sumsets at every order -/

open Finset Real Green39SimultaneousAbelianBlocks Green39NetCoverProbability Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39SimultaneousFixedCentres

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem fixed_pair {a k L : ℕ} (kp : 0<k) (test : k≤Fintype.card G)
    (budget : L≤Fintype.card G) (sample : a≤Fintype.card G) :
    ∃ T U : Finset G, k≤U.card ∧ (∀ r : ℕ,(T+r • U).card ≤ L+(r+3)*k) ∧
      chance (fun A => A+T≠univ) a ≤ ((Fintype.card G:ℝ)/k)*exp (-(L*a:ℝ)/Fintype.card G) := by
  classical
  let N := Fintype.card G
  obtain ⟨U,B,ku,lb,cap⟩ := blocks (G:=G) kp test budget
  have kk : (0:ℝ)<k := by exact_mod_cast kp
  have nn : (0:ℝ)<N := by exact_mod_cast Fintype.card_pos (α:=G)
  have sz : (k:ℝ)≤U.card := by exact_mod_cast ku
  have mass : (((univ : Finset G)+U).card:ℝ) ≤ ((N:ℝ)/k)*U.card := by
    have full : (((univ : Finset G)+U).card:ℝ) ≤ N := by exact_mod_cast card_le_univ ((univ : Finset G)+U)
    apply full.trans
    calc
      (N:ℝ) = ((N:ℝ)/k)*k := (div_mul_cancel₀ _ kk.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left sz (by positivity)
  obtain ⟨R,_,rc,net⟩ := ruzsa_covering_add (card_pos.mp (kp.trans_le ku)) mass
  refine ⟨B+(U-U),U,ku,cap,(net_failure B U R net sample).trans ?_⟩
  apply mul_le_mul rc _ (exp_nonneg _) (by positivity)
  apply exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ nn.le
  apply neg_le_neg
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast lb) (by positivity)

#print axioms fixed_pair

end Green39SimultaneousFixedCentres
