import Green29FractionalBoxPacking
import Green29FractionalRootCriterion

/-! The ternary interval gives an exact lower threshold for the exponent
on all centered integer boxes, and a necessary one for the group conjecture. -/

namespace Green29TernaryRootObstruction

open Finset Green29CartesianRootCapacity Green29IntegerIntervalRoots
  Green29FractionalTranslateCovers Green29FractionalRootCriterion
open scoped Pointwise

/-- For a fixed set, the root inequality is exactly a capacity bound. -/
theorem root_bound {G : Type*} [Group G] [DecidableEq G] (A : Finset G) {K c : ℝ}
    (hK : 0<K) :
    (∃ S : Finset G, K^(-c)*(A.card:ℝ) ≤ (S.card:ℝ) ∧ S^8 ⊆ A^4) ↔
      (A.card:ℝ) ≤ K^c*(capacity A:ℝ) := by
  have pos := Real.rpow_pos_of_pos hK c
  constructor
  · rintro ⟨S,lo,root⟩
    have cap : (S.card:ℝ) ≤ capacity A := by exact_mod_cast maximal root
    have le := lo.trans cap
    rw [Real.rpow_neg hK.le,mul_comm,←div_eq_mul_inv] at le
    simpa only [mul_comm] using (div_le_iff₀ pos).mp le
  · intro h
    obtain ⟨S,sz,root⟩ := attained A
    refine ⟨S,?_,root⟩
    rw [sz,Real.rpow_neg hK.le,mul_comm,←div_eq_mul_inv,div_le_iff₀ pos]
    simpa only [mul_comm] using h

def Boxes (c : ℝ) : Prop :=
  ∀ m d : ℕ, 0 < m → ∀ K : ℝ, 1≤K → Cover K (cart d (block m)) →
    ∃ S : Finset (Fin d → Multiplicative ℤ),
      K^(-c)*((cart d (block m)).card:ℝ) ≤ (S.card:ℝ) ∧ S^8 ⊆ (cart d (block m))^4

theorem threshold {c : ℝ} (hc : 0≤c) : Boxes c ↔ Real.log 3/Real.log 2 ≤ c := by
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),
    ←Real.le_rpow_iff_log_le (by norm_num : (0:ℝ)<3) (by norm_num : (0:ℝ)<2)]
  constructor
  · intro h
    have test := h 1 1 (by decide) 2 (by norm_num)
      (of_approx (by simpa using Green29ExactBoxCover.approximate (m := 1) (by decide) 1))
    have cap := (root_bound _ (by norm_num : (0:ℝ)<2)).mp test
    norm_num [card_cart,card_block,box_capacity] at cap
    exact cap
  · intro three m d hm K hK frac
    apply (root_bound _ (by linarith)).mpr
    rw [card_cart,card_block,box_capacity]
    push_cast
    have r : (2*(m:ℝ)+1) ≤ 3*(2*((m/2:ℕ):ℝ)+1) := by
      exact_mod_cast (show 2*m+1 ≤ 3*(2*(m/2)+1) by omega)
    have grow := pow_le_pow_left₀ (by positivity) r d
    have factor : (3:ℝ)^d ≤ K^c := by
      calc
        _ ≤ ((2:ℝ)^c)^d := pow_le_pow_left₀ (by norm_num) three d
        _ = ((2:ℝ)^d)^c := by
          rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,
            Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
        _ ≤ _ := Real.rpow_le_rpow (by positivity)
          (Green29FractionalBoxPacking.exact_lower hm d (by linarith) frac) hc
    rw [mul_pow] at grow
    exact grow.trans (mul_le_mul_of_nonneg_right factor (by positivity))

theorem necessary {C c : ℝ} (hC : 0<C) (hc : 0<c) (h : Ordinary.{0} C c) :
    Real.log 3/Real.log 2 ≤ c :=
  (threshold hc.le).mp (fun m d _ K hK frac => fractional_of_ordinary hC hc h K (cart d (block m)) hK frac)

end Green29TernaryRootObstruction

#print axioms Green29TernaryRootObstruction.root_bound
#print axioms Green29TernaryRootObstruction.Boxes
#print axioms Green29TernaryRootObstruction.threshold
#print axioms Green29TernaryRootObstruction.necessary
