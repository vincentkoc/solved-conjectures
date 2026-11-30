import Green51CalibratedOmissionSlices
import Green51UniformOrderingComparison
import Green51BinaryFullRankProducts

/-! # The rank product on a fixed slice of nonzero directions -/

open scoped Pointwise

namespace Green51ConditionalPlaneRanks
open Finset Green53BasisHoles Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow
open scoped Classical

theorem cube_population (n : ℕ) :
    (sites n).card+1=2^(n+2) ∧ Fintype.card (Cube (n+2))=2^(n+2) := by
  constructor
  · rw [sites_card,pow_add];have := Nat.two_pow_pos n;omega
  · simp [Cube,Fintype.card_pi,ZMod.card]

theorem nonzero_slice_error (n b : ℕ) (room : n+2+b+1≤(sites n).card) :
    |slice (sites n) (n+2+b+1) (fun D => ¬enclosed D)-finiteProduct b (n+2)|≤
      ((n+2+b+1:ℕ):ℝ)^2/(2:ℝ)^(n+2) := by
  let k := n+2+b+1
  let T := sites n
  have h := ordering_gap T k room (fun D => ¬enclosed D)
  have cardN : Fintype.card (Cube (n+2))=T.card+1 := (cube_population n).2.trans (cube_population n).1.symm
  have count (dec : DecidablePred (fun v : Fin k → Cube (n+2) => ¬enclosed (support v))) :
      (@Finset.filter _ (fun v : Fin k → Cube (n+2) => ¬enclosed (support v)) dec univ).card=
      Nat.card {v : Fin k → Cube (n+2) // ¬enclosed (points v)} := by
    rw [Nat.card_eq_fintype_card]
    symm
    apply Fintype.card_of_subtype
    intro v
    constructor
    · intro h
      have a := (Finset.mem_filter.mp h).2
      have eq : support v=points v := by ext x; simp [support,points]
      exact eq ▸ a
    · intro h
      apply Finset.mem_filter.mpr
      have eq : support v=points v := by ext x; simp [support,points]
      exact ⟨mem_univ _,eq.symm ▸ h⟩
  have pop : (T.card:ℝ)+1=(2:ℝ)^(n+2) := by exact_mod_cast (cube_population n).1
  change |_ - _|≤_ at h
  simp only [count,cardN,Nat.cast_add,Nat.cast_one,pop] at h
  change |slice T k _-iidFull (n+2) (n+2+b)|≤_ at h
  rw [full_product,card_powersetCard] at h
  have loss := clean_loss room
  rw [show ((T.card+1:ℕ):ℝ)=(2:ℝ)^(n+2) by exact_mod_cast (cube_population n).1,pop] at loss
  exact h.trans loss

end Green51ConditionalPlaneRanks

#print axioms Green51ConditionalPlaneRanks.cube_population
#print axioms Green51ConditionalPlaneRanks.nonzero_slice_error
