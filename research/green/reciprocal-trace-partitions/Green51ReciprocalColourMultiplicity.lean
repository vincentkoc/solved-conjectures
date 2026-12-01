import Green51ReciprocalColourRows

/-! # Exact representation counts in both trace colour classes -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs
open scoped BigOperators Classical Pointwise

namespace Green51ReciprocalColours

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

def colour (c : K) (b : F) : Set K := {x | Algebra.trace F K (c*x⁻¹)=b}

noncomputable def reps (c h : K) (b : F) : ℕ :=
  (univ.filter (fun x => x∈colour c b ∧ x+h∈colour c b)).card

theorem representation_count {c : K} (nc : c≠0) (h : K) (b : F) :
    4*(reps c h b:ℤ)=(Fintype.card K:ℤ)+rowSum c h := by
  classical
  have table (v w a : F) : (if v=a ∧ w=a then (4:ℤ) else 0)=
      1+sign a*sign v+sign a*sign w+sign v*sign w := by decide +revert
  have e (x : K) : (if x∈colour c b ∧ x+h∈colour c b then (4:ℤ) else 0)=
      1+sign b*additive (c*x⁻¹)+sign b*additive (c*(x+h)⁻¹)+
      additive (c*x⁻¹)*additive (c*(x+h)⁻¹) := by
    have e := table (Algebra.trace F K (c*x⁻¹)) (Algebra.trace F K (c*(x+h)⁻¹)) b
    by_cases both : Algebra.trace F K (c*x⁻¹)=b ∧ Algebra.trace F K (c*(x+h)⁻¹)=b
    · rw [if_pos (show x∈colour c b ∧ x+h∈colour c b from both)]
      rw [if_pos both] at e
      exact e
    · rw [if_neg (show ¬(x∈colour c b ∧ x+h∈colour c b) from both)]
      rw [if_neg both] at e
      exact e
  have translate : (∑ x : K,additive (c*(x+h)⁻¹))=0 := by
    exact (Equiv.sum_comp (Equiv.addRight h) (fun y : K => additive (c*y⁻¹))).trans (balanced_sum nc)
  calc _ = ∑ x : K,if x∈colour c b ∧ x+h∈colour c b then (4:ℤ) else 0 := by
             simp [reps,sum_ite,mul_comm]
       _ = _ := by
             simp_rw [e]
             simp only [sum_add_distrib,←mul_sum,balanced_sum nc,translate,mul_zero,add_zero,
               sum_const,card_univ,nsmul_eq_mul,mul_one,rowSum]

private theorem fourth_gap (q : ℤ) (size : 16 ≤ q) : 3*q^3 < (q-3)^4 := by
  let z := q-16
  have hz : 0 ≤ z := by dsimp [z];omega
  have ident : (q-3)^4-3*q^3=z^4+49*z^3+870*z^2+6484*z+16273 := by dsimp [z];ring
  have pos : 0 < z^4+49*z^3+870*z^2+6484*z+16273 := by positivity
  omega

theorem row_positive {c h : K} (nc : c≠0) (nh : h≠0) (size : 16 ≤ Fintype.card K) :
    0 < (Fintype.card K:ℤ)+rowSum c h := by
  let q : ℤ := Fintype.card K
  have qs : 16 ≤ q := by dsimp [q];exact_mod_cast size
  have fr : (1,c/h)≠(0:K×K) := by intro eq;exact one_ne_zero (congrArg Prod.fst eq)
  have bound := (pointwise_fourth fr).trans_lt (fourth_gap q qs)
  have lo : -(q-3) < kloosterman (1,c/h) := by
    by_contra! bad
    have h := pow_le_pow_left₀ (by omega : 0 ≤ q-3) (by omega : q-3 ≤ -kloosterman (1,c/h)) 4
    nlinarith only [h,bound]
  have sig : -1 ≤ additive (c/h) := by unfold additive sign;split <;> decide
  rw [row_kloosterman nc nh]
  change 0 < q+_
  omega

theorem both_colours {c : K} (nc : c≠0) (size : 16 ≤ Fintype.card K) (b : F) :
    colour c b+colour c b=Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro h
  have pos : 0 < reps c h b := by
    by_cases nh : h=0
    · subst h
      have row : rowSum c 0=(Fintype.card K:ℤ) := by
        have one (x : K) : additive (c*x⁻¹)*additive (c*x⁻¹)=1 := by
          rw [←additive_sum,CharTwo.add_self_eq_zero];simp [additive,sign_zero]
        simp [rowSum,one]
      have eq := representation_count nc (0:K) b
      rw [row] at eq
      omega
    · have eq := representation_count nc h b
      have good := row_positive nc nh size
      omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨left,right⟩ := (mem_filter.mp hx).2
  exact Set.mem_add.mpr ⟨x,left,x+h,right,by rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]⟩

end Green51ReciprocalColours

#print axioms Green51ReciprocalColours.representation_count
#print axioms Green51ReciprocalColours.row_positive
#print axioms Green51ReciprocalColours.both_colours
