import Green33LongShiftCoreMass

/-! Share the ordinary pair surplus between a fixed difference in the core
and representations from the residual set at large core fibers. -/
namespace Green33LongShift
open Finset Green33AsymmetricGap Green33ReflectionRigidity Green33Multiplicity
open Green33SidonProfile Green33BipartiteEnergy Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- W(s) is twice the unordered excess, with one diagonal per unordered pair. -/
def waste (A : Finset G) (s : G) := 2*(unorderedReps A s-1)

/-- Ordered representations from the two disjoint pieces spend disjoint pairs. -/
theorem disjoint_reps (A C : Finset G) (sub : C⊆A) (s : G) :
    reps C s + reps (A\C) s ≤ reps A s := by
  let F (B:Finset G) := (B ×ˢ B).filter fun p => p.1+p.2=s
  have mono {B:Finset G} (h:B⊆A) : F B⊆F A :=
    filter_subset_filter _ (product_subset_product h h)
  have disj : Disjoint (F C) (F (A\C)) := by
    apply disjoint_left.mpr
    intro p x y
    exact (mem_sdiff.mp (mem_product.mp (mem_filter.mp y).1).1).2 (mem_product.mp (mem_filter.mp x).1).1
  change (F C).card+(F (A\C)).card≤(F A).card
  rw [←card_union_of_disjoint disj]
  exact card_le_card (union_subset (mono sub) (mono sdiff_subset))

theorem off_waste (A : Finset G) (full : A+A=univ) (c : G) :
    (∑ s∈univ.erase c,(waste A s:ℝ)) ≤ gap A+unpaired A c+2 := by
  let T := univ.erase c
  have pos s : 1≤unorderedReps A s := positive_pair A (full ▸ mem_univ s)
  have h : (∑ s∈T,waste A s)+2*T.card=2*∑ s∈T,unorderedReps A s := by
    rw [show 2*T.card=∑ _s∈T,(2:ℕ) by simp [Nat.mul_comm],←sum_add_distrib,mul_sum]
    exact sum_congr rfl fun s _ => by dsimp [waste];have := pos s;omega
  have m := sum_erase_add univ (unorderedReps A) (mem_univ c)
  rw [pair_mass] at m
  have total : 2*(A.card+1).choose 2=A.card^2+A.card := by
    apply Nat.cast_injective (R:=ℝ);push_cast [Nat.cast_choose_two];ring
  have t : T.card+1=Fintype.card G := (card_erase_add_one (mem_univ c)).trans card_univ
  have r := twice_unordered A c
  have u := missing_balance A c
  change (∑ s∈T,unorderedReps A s)+_= _ at m
  have z : (∑ s∈T,waste A s)+2*Fintype.card G≤A.card^2+unpaired A c+2 := by omega
  have zr : (∑ s∈T,(waste A s:ℝ))+2*Fintype.card G≤(A.card:ℝ)^2+unpaired A c+2 := by exact_mod_cast z
  change (∑ s∈T,(waste A s:ℝ))≤(A.card:ℝ)^2-2*Fintype.card G+unpaired A c+2
  linarith

def high (C : Finset G) (c : G) (L : ℕ) :=
  (univ.erase c).filter fun s => L<reps C s

theorem joint_budget (A : Finset G) (full : A+A=univ) (c t : G) (L : ℕ)
    (long : L<addOrderOf t) :
    let C := reflectedPart A c
    let U := A\C
    let D := diffReps C t
    (D:ℝ)*(D-2)+(∑ s∈high C c L,(reps U s:ℝ)) ≤
      gap A+unpaired A c+2+2*(high C c L).card := by
  let C := reflectedPart A c
  let U := A\C
  let B := starts C t
  let T := univ.erase c
  let S := high C c L
  let X s := shiftedPairs C t s
  have cs : C⊆A := filter_subset ..
  have cost (s:G) : (X s).card+(if L<reps C s then reps U s else 0)≤
      waste A s+(if L<reps C s then 2 else 0) := by
    have hit : 1≤unorderedReps A s := positive_pair A (full ▸ mem_univ s)
    by_cases h : L<reps C s
    · rw [if_pos h,if_pos h]
      have first := shifted_le C t s
      have second := disjoint_reps A C cs s
      have third := twice_unordered A s
      dsimp only [waste,X,U]
      omega
    · rw [if_neg h,if_neg h,add_zero,add_zero]
      have mono : unorderedReps C s≤unorderedReps A s :=
        card_le_card (filter_subset_filter _ (sym2_mono cs))
      exact (low_shift C t s ((le_of_not_gt h).trans_lt long)).trans
        (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right mono _))
  have many := sum_le_sum (s:=T) (fun s _ => cost s)
  rw [sum_add_distrib,sum_add_distrib] at many
  simp only [←sum_filter] at many
  change (∑ s∈T,(X s).card)+(∑ s∈S,reps U s)≤(∑ s∈T,waste A s)+(∑ _s∈S,2) at many
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at many
  have allX : (∑ s,(X s).card)=B.card*(B.card-1) := by
    simpa [X,B,shiftedPairs,offDiag_card,Nat.mul_sub_one] using
      sum_card_fiberwise_eq_card_filter B.offDiag (univ:Finset G) (fun p:G×G=>p.1+p.2-t)
  have cent : (X c).card≤B.card := by
    apply card_le_card_of_injOn Prod.fst _ (first_inj C t c)
    exact fun p h => (mem_offDiag.mp (mem_filter.mp h).1).1
  have sums := sum_erase_add univ (fun s=>(X s).card) (mem_univ c)
  rw [allX,Nat.mul_sub_one] at sums
  change (∑ s∈T,(X s).card)+_= _ at sums
  have size : B.card=diffReps C t := finish_card C t
  have ar : B.card^2+(∑ s∈S,reps U s)≤(∑ s∈T,waste A s)+2*S.card+2*B.card := by
    have sq : B.card≤B.card*B.card := Nat.le_mul_self _
    have mx : B.card*B.card≤(∑ s∈T,(X s).card)+2*B.card := by omega
    rw [pow_two]
    omega
  rw [size] at ar
  have xr : (diffReps C t:ℝ)^2+(∑ s∈S,(reps U s:ℝ)) ≤
      (∑ s∈T,(waste A s:ℝ))+2*S.card+2*diffReps C t := by exact_mod_cast ar
  have w := off_waste A full c
  change (∑ s∈T,(waste A s:ℝ))≤_ at w
  change (diffReps C t:ℝ)*(diffReps C t-2)+(∑ s∈S,(reps U s:ℝ))≤gap A+unpaired A c+2+2*S.card
  nlinarith only [w,xr]

#print axioms disjoint_reps
#print axioms off_waste
#print axioms joint_budget
end Green33LongShift
