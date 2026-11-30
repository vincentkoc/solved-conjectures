import Green51MatchingWalkSelections
import Green51FiveSwitchAverages

/-! # The product formula for independently chosen matching signs -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingParityExtremum
open scoped BigOperators symmDiff
namespace Green51PrivateMatchingMixing

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

def sign (A : Finset β) (z : β) : ℚ := if z∈A then -1 else 1

private theorem prod_sign {α : Type*} [DecidableEq α] (T : Finset α) (Q : α → Finset β) (z : β) :
    (∏ i ∈ T,sign (Q i) z) = sign (bits Q T) z := by
  induction T using Finset.induction with
  | empty => simp [bits,sign]
  | insert i T hi ih =>
    rw [prod_insert hi,ih,show bits Q (insert i T)=Q i ∆ bits Q T from fold_insert hi]
    by_cases a : z∈Q i <;> by_cases b : z∈bits Q T <;> simp [sign,mem_symmDiff,a,b]

theorem packed_sign (Q : ι → Edge → Finset β) (M : ι → Finset Edge) (z : β) :
    sign (out Q M) z = ∏ b,sign (bits (Q b) (M b)) z := by
  simp only [out,←prod_sign,pack,prod_sigma]

def sample (v : ι → Plan) (x : ι → Fin 5) (b : ι) := select (v b) (x b)
def hitProb (Q : ι → Edge → Finset β) (v : ι → Plan) (z : β) : ℚ :=
  𝔼 x : ι → Fin 5, if z∈out Q (sample v x) then 1 else 0

theorem selection_average (Q : ι → Edge → Finset β) (v : ι → Plan) (z : β) :
    1-2*hitProb Q v z = ∏ b,𝔼 i : Fin 5,sign (bits (Q b) (select (v b) i)) z := by
  have expr (x : ι → Fin 5) :
      1-2*(if z∈out Q (sample v x) then (1:ℚ) else 0) = ∏ b,sign (bits (Q b) (select (v b) (x b))) z := by
    change _ = ∏ b,sign (bits (Q b) (sample v x b)) z
    rw [←packed_sign Q (sample v x) z]
    unfold sign
    split <;> norm_num
  rw [← Green51PartialMatchings.product_average]
  simp_rw [←expr]
  rw [expect_sub_distrib,←mul_expect,Fintype.expect_const]
  rfl

theorem focus_sign_floor (Q L : Edge → Finset β) (z : β) {v : Plan} (h : Admissible L v) :
    (-3:ℚ)/5 ≤ 𝔼 i : Fin 5, sign (bits Q (select (focus v) i)) z := by
  cases v with
  | fixed M => norm_num [focus,select,bits,sign,Fintype.expect_const]
  | cycle w =>
    have per (i : Fin 5) : sign (bits Q {w i,w (i+1)}) z =
        if decide (z∈Q (w i)) ^^ decide (z∈Q (w (i+1))) then (-1:ℚ) else 1 := by
      rw [←read_pair Q z (h.1 i).1]
      simp [sign]
    change _ ≤ 𝔼 i : Fin 5,sign (bits Q {w i,w (i+1)}) z
    simp_rw [per]
    exact five_switch (fun i => decide (z∈Q (w i)))

end Green51PrivateMatchingMixing

#print axioms Green51PrivateMatchingMixing.packed_sign
#print axioms Green51PrivateMatchingMixing.selection_average
#print axioms Green51PrivateMatchingMixing.focus_sign_floor
