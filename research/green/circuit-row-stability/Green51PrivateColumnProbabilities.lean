import Green51RowSamplingCharacters
import Green51CircuitUnionBudget

/-! # The probability gap between a private column and every other column -/

open scoped Pointwise

open Finset Green51CircuitMatching
open scoped BigOperators Classical
namespace Green51RowPacking

variable {I V : Type*} [DecidableEq I] [DecidableEq V]

def hit (S : I → Finset V) (v : V) (P : Finset I) : ℝ := if v∈bits S P then 1 else 0

theorem column_probability (S : I → Finset V) (T : Finset I) (v : V) :
    2*mean T (hit S v)=1-(-1/2:ℝ)^(incident S T v).card := by
  have eq : ∀ P : Finset I,2*hit S v P+1*sign S v P=1 := by
    intro P
    by_cases h : v∈bits S P <;> norm_num [hit,sign,h]
  have two := mean_linear T 2 1 (hit S v) (sign S v)
  rw [mean_congr T (g:=fun _ => 1) (fun P _ => eq P),mean_const,character_mean] at two
  linarith

theorem private_probability (S : I → Finset V) (T : Finset I) (v : V) (one : (incident S T v).card=1) :
    mean T (hit S v)=3/4 := by
  have h := column_probability S T v
  rw [one,pow_one] at h
  linarith

theorem other_probability (S : I → Finset V) (T : Finset I) (v : V) (other : (incident S T v).card≠1) :
    mean T (hit S v)≤9/16 := by
  have h := column_probability S T v
  let k := (incident S T v).card
  change 2*mean T (hit S v)=1-(-1/2:ℝ)^k at h
  change k≠1 at other
  by_cases small : k≤2
  · rcases (show k=0 ∨ k=2 by omega) with eq|eq <;> rw [eq] at h <;> norm_num at h <;> linarith
  have mag : |(-1/2:ℝ)^k|≤(1/2:ℝ)^3 := by
    rw [abs_pow,show |(-1/2:ℝ)|=(1/2:ℝ) by norm_num]
    exact pow_le_pow_of_le_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num) (by omega : 3≤k)
  have low := neg_abs_le ((-1/2:ℝ)^k)
  linarith

theorem mean_size (T : Finset I) : mean T (fun P => (P.card:ℝ))=3/4*T.card := by
  let S : I → Finset I := fun i => {i}
  have row {P : Finset I} (pc : P⊆T) : (P.card:ℝ)=∑ i∈T,hit S i P := by
    have b : bits S P=P := bits_singleton P
    simp [hit,b,inter_eq_right.mpr pc]
  rw [mean_congr T (g:=fun P => ∑ i∈T,hit S i P) (fun _ h => row h),mean_sums]
  have val (i : I) (hi : i∈T) : (incident S T i).card=1 := by
    have ex : incident S T i={i} := by
      ext x
      by_cases eq : x=i
      · subst x
        simp [incident,S,hi]
      · simp [incident,S,eq,Ne.symm eq]
    simp [ex]
  rw [sum_congr rfl (fun i hi => private_probability S T i (val i hi))]
  simp [mul_comm]

end Green51RowPacking

#print axioms Green51RowPacking.column_probability
#print axioms Green51RowPacking.private_probability
#print axioms Green51RowPacking.other_probability
#print axioms Green51RowPacking.mean_size
