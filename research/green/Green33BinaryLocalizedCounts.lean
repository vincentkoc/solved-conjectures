import Green33BinarySliceEnergy
import Green33FifthPatternAverage

/-! Localizing a dilation output to a binary coset restricts its first
label to that coset. The level approximation transfers to every slice. -/
namespace Green33EvenOrderDefect
open Finset Green33CrossDilation
open scoped Classical
variable {G K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup K] [DecidableEq K]

omit [Fintype G] in
theorem localized_count (D:Finset G) (π:G→+K) (φ:G→+G) (kill:∀ x,π (φ x)=0) (w:K) (z:G):
    labeled (cell D π w) D φ z=if π z=w then labeled D D φ z else 0 := by
  have key (a b:G) (eq:a+φ b=z):π a=π z:=by rw [←eq,map_add,kill,add_zero]
  by_cases here:π z=w
  · rw [if_pos here];unfold labeled;congr 1;ext p
    simp only [cell,mem_filter,mem_product]
    grind
  · rw [if_neg here]
    apply card_eq_zero.mpr;apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨a,b⟩ hp
    obtain ⟨within,eq⟩:=mem_filter.mp hp
    exact here ((key a b eq).symm.trans (mem_filter.mp (mem_product.mp within).1).2)

theorem localized_moments (D:Finset G) (π:G→+K) (φ:G→+G) (kill:∀ x,π (φ x)=0) (w:K):
    (∑ z∈groupFiber π w,labeled D D φ z)=(cell D π w).card*D.card ∧
      (∑ z∈groupFiber π w,(labeled D D φ z)^2)=∑ z:G,(labeled (cell D π w) D φ z)^2 := by
  have m:=labeled_mass (cell D π w) D φ
  simp only [localized_count D π φ kill w,←sum_filter] at m
  refine ⟨m,?_⟩
  simp only [localized_count D π φ kill w,ite_pow,zero_pow (by decide:2≠0),←sum_filter,groupFiber]

omit [AddCommGroup G] [DecidableEq G] in
theorem local_level_error (f:G→ℕ) (r:ℕ) (U:Finset G):
    |(∑ z∈U,(f z:ℝ))-(r:ℝ)*U.card-3*(∑ z∈U,indicator f r z)|≤
      ∑ z:G,((f z:ℝ)-r-3*indicator f r z)^2 := by
  let b (z:G):ℤ:=(f z:ℤ)-r-3*(upperBit f r z).val
  have cast (z:G):(b z:ℝ)=(f z:ℝ)-r-3*indicator f r z:=by simp [b,indicator]
  have ab (z:G):|(b z:ℝ)|≤(b z:ℝ)^2:=by
    rw [abs_le]
    constructor
    · have h:=Int.le_self_sq (-b z)
      rw [neg_sq] at h
      have real:(-(b z:ℝ))≤(b z:ℝ)^2:=by exact_mod_cast h
      linarith
    · exact_mod_cast Int.le_self_sq (b z)
  have m:(∑ z∈U,(b z:ℝ))=(∑ z∈U,(f z:ℝ))-(r:ℝ)*U.card-3*(∑ z∈U,indicator f r z):=by
    simp only [cast,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum];ring
  rw [←m]
  calc _ ≤ ∑ z∈U,|(b z:ℝ)|:=abs_sum_le_sum_abs _ _
       _ ≤ ∑ z∈U,(b z:ℝ)^2:=sum_le_sum (fun z _=>ab z)
       _ ≤ ∑ z:G,(b z:ℝ)^2:=sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _=>sq_nonneg _)
       _ = _:=sum_congr rfl (fun z _=>by rw [cast])

#print axioms localized_moments
#print axioms local_level_error
end Green33EvenOrderDefect
