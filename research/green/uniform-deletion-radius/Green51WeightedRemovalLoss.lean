import Green51WeightedEditOverlap
import Green51AdaptiveEditBudget

/-! # First-order loss after arbitrary removals from one fixed sample -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers Green51RootedSumsetInfluence
namespace Green51HereditaryEditRadius
open scoped Classical Pointwise

theorem deletion_scores {n : ℕ} {A B : Finset (Cube n)} (sub : B⊆A) (x : Cube n) :
    influence A x ≤ influence B x+(A\B).card ∧
    influence B x ≤ influence A x+∑ z∈(A\B).erase x,weight A (x+z) := by
  have empty : B\A=∅ := sdiff_eq_empty_iff_subset.mpr sub
  have up := directed_comparison (B:=A) x (show row_cap B B.card from fun _ _ => card_le_card (filter_subset ..))
  rw [empty,card_empty,Nat.mul_zero,Nat.add_zero] at up
  refine ⟨up,?_⟩
  have incl := exposed_difference A B x
  rw [empty,empty_union] at incl
  have diff := (card_le_card incl).trans (card_biUnion_le ..)
  have cover : fresh_points B x ⊆ fresh_points A x∪(fresh_points B x\fresh_points A x) := by
    intro y hy;by_cases h : y∈fresh_points A x <;> simp [hy,h]
  have c := (card_le_card cover).trans (card_union_le ..)
  unfold influence weight
  omega

theorem removal_bracket {n : ℕ} {A B : Finset (Cube n)} (sub : B⊆A) :
    let U := A\B
    (B+B).card+(∑ x∈U,influence A x) ≤ (A+A).card+U.card^2+interaction A U ∧
    (A+A).card ≤ (B+B).card+(∑ x∈U,influence A x)+U.card^2+interaction A U := by
  let U := A\B
  have dis : Disjoint U B := disjoint_left.mpr fun x hx hb => (mem_sdiff.mp hx).2 hb
  have join : B∪U=A := by ext x;by_cases m : x∈B <;> simp [U,m,show x∈B → x∈A from fun z => sub z]
  obtain ⟨lo,hi⟩ := weighted_batch B U dis
  rw [join] at lo hi
  have e := interaction_mono (U:=U) sub Subset.rfl
  have a := sum_le_sum (s:=U) (fun x _ => (deletion_scores sub x).1)
  have b := sum_le_sum (s:=U) (fun x _ => (deletion_scores sub x).2)
  change (∑ x∈U,influence A x) ≤ ∑ x∈U,(influence B x+U.card) at a
  change (∑ x∈U,influence B x) ≤ ∑ x∈U,(influence A x+∑ z∈U.erase x,weight A (x+z)) at b
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at a b
  rw [←ordered_sum U (fun x z => weight A (x+z))] at b
  change _ ≤ _+interaction A U at b
  change (B+B).card+(∑ x∈U,influence A x) ≤ (A+A).card+U.card^2+interaction A U ∧ _
  constructor <;> nlinarith only [a,b,e,lo,hi]

theorem local_removal {n : ℕ} {A B : Finset (Cube n)} (sub : B⊆A) {m τ : ℝ}
    (error : ∀ x∈A\B, |(influence A x:ℝ)-m|≤τ) :
    |((A+A).card:ℝ)-(B+B).card-(A\B).card*m| ≤
      (A\B).card*τ+((A\B).card:ℝ)^2+interaction A (A\B) := by
  let U := A\B
  obtain ⟨lo,hi⟩ := removal_bracket sub
  have lower : ((B+B).card:ℝ)+(∑ x∈U,(influence A x:ℝ)) ≤ (A+A).card+(U.card:ℝ)^2+interaction A U := by exact_mod_cast lo
  have upper : ((A+A).card:ℝ) ≤ (B+B).card+(∑ x∈U,(influence A x:ℝ))+(U.card:ℝ)^2+interaction A U := by exact_mod_cast hi
  have p := sum_le_sum (s:=U) (fun x hx => (show (influence A x:ℝ)≤ m+τ by have h:=(abs_le.mp (error x hx)).2;linarith))
  have q := sum_le_sum (s:=U) (fun x hx => (show m-τ≤(influence A x:ℝ) by have h:=(abs_le.mp (error x hx)).1;linarith))
  simp only [sum_const,nsmul_eq_mul] at p q
  change |((A+A).card:ℝ)-(B+B).card-U.card*m| ≤ (U.card:ℝ)*τ+(U.card:ℝ)^2+interaction A U
  rw [abs_le];constructor <;> nlinarith only [lower,upper,p,q]

theorem deletion_fit {n : ℕ} {A B : Finset (Cube n)} (sub : B⊆A) (s H : ℕ) {η : ℝ}
    (ep : 0<η) (sz : A.card=s) (limit : (A\B).card≤H) (energy : (H:ℝ)^2*(fifth A:ℝ) < η^4*(s:ℝ)^4) :
    (interaction A (A\B):ℝ) ≤ η*(A\B).card*s := by
  let U := A\B
  have up : (interaction A U:ℝ)^4 ≤ (U.card:ℝ)^6*(fifth A:ℝ) := by
    exact_mod_cast interaction_bound (sdiff_subset : U⊆A)
  have hh : (U.card:ℝ)^2≤(H:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left limit 2
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  change (interaction A U:ℝ)^4 ≤ (η*U.card*s)^4
  have q := mul_le_mul_of_nonneg_right hh (show 0≤(fifth A:ℝ) by positivity)
  have w := mul_le_mul_of_nonneg_left (q.trans energy.le) (show 0≤(U.card:ℝ)^4 by positivity)
  nlinarith only [up,w]

end Green51HereditaryEditRadius

#print axioms Green51HereditaryEditRadius.deletion_scores
#print axioms Green51HereditaryEditRadius.removal_bracket
#print axioms Green51HereditaryEditRadius.local_removal
#print axioms Green51HereditaryEditRadius.deletion_fit
