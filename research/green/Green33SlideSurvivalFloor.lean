import Mathlib

/-! Occupancy bounds for independently translated pairs of quotient layers. -/
open Finset
open scoped BigOperators
namespace Green33SlideFloor

/-- Independent shifts of disjoint pairs give a product of miss fractions.
If these pairs initially cover a fraction u, their expected covered fraction
is at least (1−exp(−1))u. -/
theorem independent_hit_floor {J:Type*} [Fintype J] (p:J→ℝ)
    (cap:∀ j,p j≤1) (u:ℝ) (un:0≤u) (uc:u≤1) (cover:u≤∑ j,p j) :
    (1-Real.exp (-1))*u≤1-∏ j,(1-p j) := by
  have prod : (∏ j,(1-p j))≤Real.exp (-(∑ j,p j)) := by
    rw [←sum_neg_distrib,Real.exp_sum]
    apply prod_le_prod
    · intro j _;linarith [cap j]
    · intro j _
      have e:=Real.add_one_le_exp (-p j)
      linarith
  have mono:=Real.exp_le_exp.mpr (neg_le_neg cover)
  have chord:=convexOn_exp.2 (Set.mem_univ (-1:ℝ)) (Set.mem_univ (0:ℝ)) un (sub_nonneg.mpr uc)
    (show u+(1-u)=1 by ring)
  simp only [smul_eq_mul,mul_neg_one,mul_zero,add_zero,Real.exp_zero,mul_one] at chord
  nlinarith
#print axioms independent_hit_floor

variable {C G:Type*} [Fintype C] [DecidableEq C] [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Replace one shift per disjoint pair by the shifted target coordinate.
Applying the change twice restores the original tuple. -/
def phaseChange (L:Finset C) (mate:C→C) (sep:∀ i∈L,mate i∉L) (x:G) :
    (C→G) ≃ (C→G) := by
  let f (h:C→G) (i:C):=if i∈L then x-(h i+h (mate i)) else h i
  have inv:Function.Involutive f:=by
    intro h
    funext i
    by_cases inside:i∈L
    · simp only [f,if_pos inside,if_neg (sep i inside)]
      abel
    · simp only [f,if_neg inside]
  exact ⟨f,f,inv,inv⟩

/-- If the original pair supports cover U targets in a kernel of order K,
an independently shifted fixed target is hit with probability at least
(1−1/e) U/K. The unused quotient coordinates may be chosen freely. -/
theorem matching_floor (L:Finset C) (mate:C→C) (sep:∀ i∈L,mate i∉L) (x:G)
    (S:C→Finset G) (unused:∀ i,i∉L → S i=∅) (hit:(C→G)→Prop) [DecidablePred hit]
    (witness:∀ h i,i∈L → x-(h i+h (mate i))∈S i → hit h) :
    (1-Real.exp (-1))*((univ.biUnion S).card:ℝ)/Fintype.card G ≤
      ((univ.filter hit).card:ℝ)/(Fintype.card G:ℝ)^Fintype.card C := by
  classical
  let E:=phaseChange L mate sep x
  let U:=univ.biUnion S
  let k:ℝ:=Fintype.card G
  let d:ℝ:=k^Fintype.card C
  have kp:0<k:=by dsimp [k];positivity
  have dp:0<d:=by dsimp [d];positivity
  have miss:(univ.filter fun h => ¬hit h).card≤∏ i,(S i)ᶜ.card:=by
    rw [←Fintype.card_piFinset]
    apply card_le_card_of_injOn E _ E.injective.injOn
    intro h bad
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi:i∈L
    · apply mem_compl.mpr
      change (if i∈L then x-(h i+h (mate i)) else h i)∉S i
      rw [if_pos hi]
      exact fun present => (mem_filter.mp bad).2 (witness h i hi present)
    · simp [unused i hi]
  let p (i:C):ℝ:=(S i).card/k
  have ht:∀ i,p i≤1:=by
    intro i
    apply (div_le_iff₀ kp).mpr
    simpa [k] using (Nat.cast_le (α:=ℝ)).mpr (card_le_univ (S i))
  have covered:(U.card:ℝ)/k≤∑ i,p i := by
    dsimp only [p]
    rw [←sum_div]
    apply div_le_div_of_nonneg_right _ kp.le
    exact_mod_cast card_biUnion_le
  have uc:(U.card:ℝ)/k≤1:=by
    apply (div_le_iff₀ kp).mpr
    simpa [k] using (Nat.cast_le (α:=ℝ)).mpr (card_le_univ U)
  have bound:=independent_hit_floor p ht (U.card/k) (by positivity) uc covered
  have eq (i:C):1-p i=((S i)ᶜ.card:ℝ)/k:=by
    rw [card_compl,Nat.cast_sub (card_le_univ _)]
    change 1-(S i).card/k=(k-(S i).card)/k
    field_simp
  simp_rw [eq] at bound
  rw [prod_div_distrib] at bound
  simp only [prod_const,card_univ] at bound
  have sumN:=card_filter_add_card_filter_not (s:=(univ:Finset (C→G))) (p:=hit)
  have totals:((univ.filter hit).card:ℝ)+((univ.filter fun h=>¬hit h).card:ℝ)=d := by
    dsimp only [d,k]
    exact_mod_cast (by simpa [Fintype.card_fun] using sumN :
      (univ.filter hit).card+(univ.filter fun h=>¬hit h).card=(Fintype.card G)^Fintype.card C)
  have bad:((univ.filter fun h=>¬hit h).card:ℝ)≤∏ i,((S i)ᶜ.card:ℝ):=by exact_mod_cast miss
  rw [mul_div_assoc]
  apply bound.trans
  change 1-_/d≤_/d
  field_simp [dp.ne']
  linarith
#print axioms matching_floor

end Green33SlideFloor
