import Green51MatchingOccupancyFlip

/-! # Charging half a shared coordinate per independently randomized block -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching
open scoped BigOperators
namespace Green51PrivateMatchingMixing

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

theorem input_charge (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z)
    (grow : Expands Q) (v : ι → Plan) (ok : ∀ b i, IsMatching (select (v b) i)) (G : ℚ)
    (cost : ∀ x : ι → Fin 5,G ≤ ∑ b,(((sample v x b).card:ℚ)-
      ((bits (fun e => Q b e ∩ exclusive Z Q b) (sample v x b)).card:ℚ))) :
    G ≤ ∑ z ∈ shared Z Q,hitProb Q v z := by
  classical
  have point (x : ι → Fin 5) : G ≤ ∑ z ∈ shared Z Q,if z∈out Q (sample v x) then (1:ℚ) else 0 := by
    have lhs := grow _ (pack_matching (sample v x) (fun b => ok b (x b)))
    have rhs := shared_output_budget Z Q sub (sample v x)
    rw [card_pack] at lhs
    have h : (∑ b,(sample v x b).card) ≤ ((shared Z Q) ∩ out Q (sample v x)).card+
        ∑ b,(bits (fun e => Q b e ∩ exclusive Z Q b) (sample v x b)).card := lhs.trans rhs
    have hr : (∑ b,((sample v x b).card:ℚ)) ≤ (((shared Z Q) ∩ out Q (sample v x)).card:ℚ)+
        ∑ b,((bits (fun e => Q b e ∩ exclusive Z Q b) (sample v x b)).card:ℚ) := by exact_mod_cast h
    have bound := cost x
    rw [sum_sub_distrib] at bound
    rw [sum_boole,filter_mem_eq_inter]
    linarith
  have avg := expect_le_expect (s:=univ) (fun x _ => point x)
  rw [Fintype.expect_const,expect_sum_comm] at avg
  exact avg

theorem mixed_budget (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z)
    (grow : Expands Q) (v : ι → Plan) (ok : ∀ b, Admissible (fun e => Q b e ∩ exclusive Z Q b) (v b)) :
    (∑ b,gain (fun e => Q b e ∩ exclusive Z Q b) (v b))+(∑ b,active (v b))/2 ≤ ((shared Z Q).card:ℚ) := by
  let L (b : ι) (e : Edge) := Q b e ∩ exclusive Z Q b
  have full := input_charge Z Q sub grow v (fun b i => select_matching (ok b) i)
    (∑ b,gain (L b) (v b)) (fun x => by
      simp only [sample,local_difference (ok _) _,L,le_refl])
  have restricted := input_charge Z Q sub grow (focus ∘ v) (fun b i => focused_matching (ok b) i)
    (2*∑ b,active (v b)) (fun x => by
      simp only [sample,Function.comp_apply,focused_size (ok _) _,focused_empty (ok _) _,card_empty,Nat.cast_zero,sub_zero,←mul_sum,le_refl])
  have cap := sum_le_sum (s:=shared Z Q) (fun z _ => occupancy_flip Q L v ok z)
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,←sum_div] at cap
  change (∑ b,gain (L b) (v b))+(∑ b,active (v b))/2 ≤ ((shared Z Q).card:ℚ)
  linarith

end Green51PrivateMatchingMixing

#print axioms Green51PrivateMatchingMixing.input_charge
#print axioms Green51PrivateMatchingMixing.mixed_budget
