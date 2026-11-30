import Green51FixedCountAffineRank
import Green51IidFlatWindow

/-! # The conditioning error for any dimension after removing zero -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Green53BasisHoles Green51ConditionalPlaneRanks
open scoped Classical

noncomputable def ordered (d r k : ℕ) : ℝ :=
  ((univ.filter (fun a : Fin k → Cube d => avoidsFlat r (univ.image a))).card:ℝ)/((2:ℝ)^d)^k

theorem ordered_unit (d r k : ℕ) : ordered d r k ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · unfold ordered;positivity
  · unfold ordered
    apply (div_le_one (by positivity)).mpr
    have h := card_le_card (filter_subset (fun a : Fin k → Cube d => avoidsFlat r (univ.image a)) univ)
    simpa [Cube,Fintype.card_fun,ZMod.card] using (Nat.cast_le (α:=ℝ)).mpr h

theorem punctured_slice (d r k : ℕ) (cap : k≤((univ : Finset (Cube d)).erase 0).card) :
    |slice ((univ : Finset (Cube d)).erase 0) k (avoidsFlat r)-ordered d r k|≤(k:ℝ)^2/(2:ℝ)^d := by
  let T := (univ : Finset (Cube d)).erase 0
  have h := ordering_gap T k cap (avoidsFlat r)
  have cardN : T.card+1=2^d := by
    dsimp [T]
    rw [card_erase_add_one (mem_univ _)]
    simp [Cube,Fintype.card_fun,ZMod.card]
  have pop : (T.card:ℝ)+1=(2:ℝ)^d := by exact_mod_cast cardN
  have pop' : (Fintype.card (Cube d):ℝ)=(2:ℝ)^d := by simp [Cube,Fintype.card_fun,ZMod.card]
  change |_ - _|≤_ at h
  rw [pop',card_powersetCard] at h
  have loss := clean_loss cap
  rw [show ((T.card+1:ℕ):ℝ)=(2:ℝ)^d by exact_mod_cast cardN,pop] at loss
  refine Eq.trans_le ?_ (h.trans loss)
  simp only [Green51ConditionalPlaneRanks.slice,card_powersetCard,ordered,support,T]
  apply congrArg abs
  apply congrArg₂ (fun a b : ℝ => a-b)
  all_goals apply congrArg₂ (fun a b : ℝ => a/b)
  all_goals first | rfl | (apply congrArg (Nat.cast : ℕ → ℝ); apply congrArg Finset.card; ext x; simp)

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.ordered_unit
#print axioms Green51FixedCodimensionFlats.punctured_slice
