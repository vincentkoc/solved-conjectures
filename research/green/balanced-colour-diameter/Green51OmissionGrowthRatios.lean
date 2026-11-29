import Green51AvoidingSetGrowth

/-! # Extension ratios for uniform subsets omitting prescribed sums -/

open scoped Pointwise

open Finset Green51PartitionFailure
open scoped Classical Pointwise
namespace Green51BalancedOmissions
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]

noncomputable def omission_rate (A T : Finset V) (k : ℕ) : ℝ :=
  ((avoiding A T k).card:ℝ)/(A.card.choose k:ℝ)

theorem omission_zero (A T : Finset V) : omission_rate A T 0=1 := by
  have eq : avoiding A T 0 = {∅} := by
    ext S
    simp only [avoiding,mem_filter,mem_powersetCard,mem_singleton]
    constructor
    · exact fun h => card_eq_zero.mp h.1.2
    · rintro rfl
      simp
  simp [omission_rate,eq]

theorem extension_ratio (A T : Finset V) (nz : 0∉T) {j : ℕ}
    (space : (T.card+1)*j < A.card) :
    omission_rate A T j * (((A.card:ℝ)-((T.card:ℝ)+1)*j)/(A.card-j:ℝ)) ≤
      omission_rate A T (j+1) := by
  have jl := (Nat.le_mul_of_pos_left j (Nat.succ_pos T.card)).trans_lt space
  have den : 0 < (A.card.choose j:ℝ) := by exact_mod_cast Nat.choose_pos jl.le
  have next : 0 < (A.card.choose (j+1):ℝ) := by exact_mod_cast Nat.choose_pos jl
  have size : (j:ℝ) < A.card := by exact_mod_cast jl
  have ratio := (Nat.cast_inj (R:=ℝ)).mpr (Nat.choose_succ_right_eq A.card j)
  push_cast [Nat.cast_sub jl.le] at ratio
  have grow := (Nat.cast_le (α:=ℝ)).mpr (avoiding_growth A T nz j)
  push_cast [Nat.cast_sub space.le] at grow
  have jp : (0:ℝ)<j+1 := by positivity
  dsimp only [omission_rate]
  apply (le_div_iff₀ next).mpr
  calc _ = (((avoiding A T j).card:ℝ)*((A.card:ℝ)-((T.card:ℝ)+1)*j))/((j:ℝ)+1) := by
              field_simp [den.ne', (sub_pos.mpr size).ne',jp.ne']
              nlinarith only [congrArg (fun w : ℝ => w*((avoiding A T j).card:ℝ)*((A.card:ℝ)-((T.card:ℝ)+1)*j)) ratio]
       _ ≤ _ := (div_le_iff₀ jp).mpr grow

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.omission_rate
#print axioms Green51BalancedOmissions.omission_zero
#print axioms Green51BalancedOmissions.extension_ratio
