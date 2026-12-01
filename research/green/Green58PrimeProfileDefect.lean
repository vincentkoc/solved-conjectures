import Green58PrimeCollisionBudget

/-! Pearson divergence of the equally weighted original and reflected residue laws. -/

namespace Green58PrimeProfileDefect
open Finset Real Green58PrimeCollisionBudget Green58ReflectedResidueProfiles Green58PrimeSumMatching
open scoped Classical
noncomputable section

def mixed (A B : Finset ℕ) (p : ℕ) (r : ZMod p) : ℝ :=
  (cell (fun a : ℕ => (a:ZMod p)) A r/A.card +
    cell (fun b : ℕ => -(b:ZMod p)) B r/B.card)/2

def defect (A B : Finset ℕ) (p : ℕ) : ℝ :=
  (p:ℝ)/4 * (selfCount A p/(A.card:ℝ)^2 + selfCount B p/(B.card:ℝ)^2 +
    2*(matchCount A B p:ℝ)/(A.card*B.card)) - 1

theorem mixed_total (A B : Finset ℕ) (hA : A.Nonempty) (hB : B.Nonempty)
    (p : ℕ) [NeZero p] : ∑ r, mixed A B p r = 1 := by
  have a : (A.card:ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have b : (B.card:ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  simp only [mixed, ← sum_div, sum_add_distrib, total, div_self a, div_self b]
  norm_num

theorem local_identity (A B : Finset ℕ) (hA : A.Nonempty) (hB : B.Nonempty)
    (p : ℕ) [NeZero p] :
    defect A B p = (p:ℝ)*∑ r, (mixed A B p r-1/p)^2 := by
  let u := cell (fun a : ℕ => (a:ZMod p)) A
  let v := cell (fun b : ℕ => -(b:ZMod p)) B
  have au : (∑ r, u r^2) = selfCount A p := same_side A _ (residue_cast p)
  have bv : (∑ r, v r^2) = selfCount B p :=
    same_side B _ fun a b => by simp only [neg_inj]; exact residue_cast p a b
  have uv : (∑ r, u r*v r) = matchCount A B p := opposite_sides A B
  have sq (r : ZMod p) : (mixed A B p r)^2 =
      ((u r)^2/(A.card:ℝ)^2+(v r)^2/(B.card:ℝ)^2+2*(u r*v r)/(A.card*B.card))/4 := by
    dsimp [mixed, u, v]
    ring
  have centered (r : ZMod p) : (mixed A B p r-1/p)^2 =
      mixed A B p r^2 - 2*mixed A B p r/p + (1/(p:ℝ))^2 := by ring
  simp_rw [centered]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum, mixed_total A B hA hB,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  simp_rw [sq]
  simp only [← sum_div, sum_add_distrib, ← mul_sum, au, bv, uv, defect]
  have ne : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp
  ring

theorem nonneg (A B : Finset ℕ) (hA : A.Nonempty) (hB : B.Nonempty)
    (p : ℕ) [NeZero p] : 0 ≤ defect A B p := by
  rw [local_identity A B hA hB]
  positivity

#print axioms Green58PrimeProfileDefect.mixed
#print axioms Green58PrimeProfileDefect.defect
#print axioms Green58PrimeProfileDefect.mixed_total
#print axioms Green58PrimeProfileDefect.local_identity
#print axioms Green58PrimeProfileDefect.nonneg

end
end Green58PrimeProfileDefect
