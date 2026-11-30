import Green51MixedSumsetFrequencies
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # A compressed part forces excess mass in large mixed representation counts -/

open scoped Pointwise

open Finset Real Green51CrossSumProfiles
namespace Green51SharpMixedMenus
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G]

def reps (B A : Finset G) (z : G) := (B∩translate_row A z).card

theorem total_reps (B A : Finset G) : (∑ z : G,reps B A z)=B.card*A.card := by
  classical
  let rel (x z : G) := x∈translate_row A z
  have first (x : G) : ((univ : Finset G).bipartiteAbove rel x).card=A.card := by
    change (column univ (translate_row A) x).card=A.card
    rw [translate_column,card_image_of_injective _ (add_right_injective x)]
  have last (z : G) : B.bipartiteBelow rel z=B∩translate_row A z := by
    ext x;simp [mem_bipartiteBelow,rel]
  have eq := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=B) (t:=univ) rel
  rw [sum_congr rfl (fun x _ => first x),sum_const,smul_eq_mul] at eq
  simpa only [last,reps] using eq.symm

noncomputable def truncated_mean (B A : Finset G) (J : ℕ) : ℝ :=
  ∑ j∈range (J+1),(j:ℝ)*fraction univ (translate_row A) B j

theorem truncated_rows (B A : Finset G) (J : ℕ) :
    truncated_mean B A J=(∑ z : G,if reps B A z≤J then (reps B A z:ℝ) else 0)/Fintype.card G := by
  classical
  unfold truncated_mean fraction
  simp_rw [←mul_div_assoc]
  rw [←sum_div,card_univ]
  congr 1
  simp_rw [row_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  change (∑ j∈range (J+1),(j:ℝ)*(if reps B A z=j then 1 else 0))=_
  simp_rw [mul_ite,mul_one,mul_zero]
  by_cases h : reps B A z≤J <;> simp [h,Nat.lt_succ_iff]

theorem truncated_bound (B A P : Finset G) (sub : P⊆B) (J : ℕ) :
    truncated_mean B A J*Fintype.card G≤(J:ℝ)*(P+A).card+(B.card-P.card:ℕ)*A.card := by
  classical
  let C := B\P
  have pt (z : G) :
      (if reps B A z≤J then (reps B A z:ℝ) else 0)≤(if z∈P+A then (J:ℝ) else 0)+(reps C A z:ℝ) := by
    by_cases mem : z∈P+A
    · rw [if_pos mem];split_ifs with small
      · exact (show (reps B A z:ℝ)≤J by exact_mod_cast small).trans (le_add_of_nonneg_right (by positivity))
      · positivity
    · have eq : B∩translate_row A z=C∩translate_row A z := by
        ext x
        constructor
        · intro hx
          obtain ⟨bx,tx⟩ := mem_inter.mp hx
          have nx : x∉P := fun px => mem ((row_nonempty A P z).mp ⟨x,mem_inter.mpr ⟨px,tx⟩⟩)
          exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨bx,nx⟩,tx⟩
        · intro hx;obtain ⟨cx,tx⟩ := mem_inter.mp hx
          exact mem_inter.mpr ⟨(mem_sdiff.mp cx).1,tx⟩
      have same : reps B A z=reps C A z := congrArg card eq
      simp only [if_neg mem,zero_add,same];split_ifs <;> first | exact le_rfl | positivity
  have npos : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [truncated_rows,div_mul_cancel₀ _ (ne_of_gt npos)]
  have v := sum_le_sum (s:=(univ : Finset G)) (fun z _ => pt z)
  have size : C.card=B.card-P.card := card_sdiff_of_subset sub
  have mass : (∑ z : G,(reps C A z:ℝ))=(C.card:ℝ)*A.card := by exact_mod_cast total_reps C A
  rw [sum_add_distrib,mass,size] at v
  simpa [←sum_filter,mul_comm] using v

end Green51SharpMixedMenus

#print axioms Green51SharpMixedMenus.reps
#print axioms Green51SharpMixedMenus.total_reps
#print axioms Green51SharpMixedMenus.truncated_mean
#print axioms Green51SharpMixedMenus.truncated_rows
#print axioms Green51SharpMixedMenus.truncated_bound
