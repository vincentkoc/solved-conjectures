import Green51BernoulliLevelWeights
import Green51ConditioningErrorBound

/-! # Uniform accuracy after conditioning on the number of missing directions -/

open scoped Pointwise

namespace Green51ConditionalPlaneRanks
open Finset Green53BasisHoles Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow
open scoped Classical Pointwise

noncomputable def slice {X : Type*} [DecidableEq X] (T : Finset X) (k : ℕ) (P : Finset X → Prop) : ℝ :=
  (((T.powersetCard k).filter P).card : ℝ)/(T.powersetCard k).card

theorem slice_unit {X : Type*} [DecidableEq X] (T : Finset X) (k : ℕ) (P : Finset X → Prop)
    (room : k≤ T.card) : slice T k P ∈ Set.Icc (0:ℝ) 1 := by
  have pos : 0<(T.powersetCard k).card := by rw [card_powersetCard];exact Nat.choose_pos room
  constructor
  · unfold slice; positivity
  · apply (div_le_one (by exact_mod_cast pos)).mpr
    exact_mod_cast card_le_card (filter_subset _ _)

theorem level_factor {X : Type*} [DecidableEq X] (q : ℝ) (T : Finset X) (k : ℕ)
    (P : Finset X → Prop) (room : k≤ T.card) :
    prob q T (fun D => D.card=k ∧ P D) = slice T k P * atom T.card k q := by
  rw [level_joint,slice,card_powersetCard,atom]
  have pos : (0:ℝ)< T.card.choose k := by exact_mod_cast Nat.choose_pos room
  field_simp <;> ring

noncomputable def conditional (n k : ℕ) (p : ℝ) (P : Finset (Cube (n+2)) → Prop) : ℝ :=
  tracking n p (fun D => D.card=k ∧ P D)/tracking n p (fun D => D.card=k)

theorem conditional_error {n k : ℕ} {p : ℝ} (lo : 0≤ p) (hi : p≤1)
    (mean : hole_mean n p=k) (big : 2≤ k) (room : k<(sites n).card)
    (tiny : budget n p≤1/1024) (small : 8*k*(32*Real.sqrt (budget n p))≤1)
    (P : Finset (Cube (n+2)) → Prop) :
    0< tracking n p (fun D => D.card=k) ∧
    |conditional n k p P-slice (sites n) k P|≤16*k*(32*Real.sqrt (budget n p)) := by
  have qnn : 0≤ vacancy n p := pow_nonneg (single_cell_unit lo hi).1 _
  have eq : ((sites n).card:ℝ)*vacancy n p=k := mean
  have strict : vacancy n p<1 := by
    by_contra! h
    have c := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (sites n).card)
    have lim : (k:ℝ)<(sites n).card := by exact_mod_cast room
    linarith
  have kp : (0:ℝ)< k := by exact_mod_cast (show 0< k by omega)
  have live : 1≤ hole_mean n p := by rw [mean];exact_mod_cast (show 1≤ k by omega)
  have den := physical_discrepancy lo hi live tiny (fun D => D.card=k)
  have num := physical_discrepancy lo hi live tiny (fun D => D.card=k ∧ P D)
  rw [level_mass] at den
  rw [level_factor _ _ _ _ room.le] at num
  exact ratio_error kp (by positivity) (slice_unit _ _ _ room.le)
    (mode_lower qnn strict eq room.le big) small num den

end Green51ConditionalPlaneRanks

#print axioms Green51ConditionalPlaneRanks.slice_unit
#print axioms Green51ConditionalPlaneRanks.level_factor
#print axioms Green51ConditionalPlaneRanks.conditional_error
