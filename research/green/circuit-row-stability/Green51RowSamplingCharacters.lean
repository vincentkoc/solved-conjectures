import Green39WeightedSubsetAverage
import Green51ParitySupportMean

/-! # Biased sampling and the parity of a binary incidence column -/

open scoped Pointwise

open Finset Green51CircuitMatching Green39WeightedSubsetAverage
open scoped BigOperators Classical symmDiff
namespace Green51RowPacking

variable {I V : Type*} [DecidableEq I] [DecidableEq V]

noncomputable def mean (T : Finset I) (f : Finset I → ℝ) : ℝ := avg (3/4) (1/4) T f

theorem mean_const (T : Finset I) (b : ℝ) : mean T (fun _ => b)=b := by
  classical
  induction T using Finset.induction with
  | empty => simp [mean]
  | insert i T hi ih =>
    rw [mean,avg_insert _ _ hi]
    simpa only [mean,show (1/4:ℝ)*b+3/4*b=b by ring] using ih

theorem mean_linear (T : Finset I) (a b : ℝ) (f g : Finset I → ℝ) :
    mean T (fun P => a*f P+b*g P)=a*mean T f+b*mean T g := by
  unfold mean avg
  rw [mul_sum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem mean_congr (T : Finset I) {f g : Finset I → ℝ} (eq : ∀ P⊆T,f P=g P) : mean T f=mean T g := by
  unfold mean avg
  exact sum_congr rfl (fun P h => by rw [eq P (mem_powerset.mp h)])

theorem mean_sums {E : Type*} (T : Finset I) (Z : Finset E) (f : E → Finset I → ℝ) :
    mean T (fun P => ∑ a∈Z,f a P)=∑ a∈Z,mean T (f a) := by
  unfold mean avg
  simp_rw [mul_sum]
  rw [sum_comm]

def incident (S : I → Finset V) (T : Finset I) (v : V) := T.filter (fun i => v∈S i)

def sign (S : I → Finset V) (v : V) (P : Finset I) : ℝ := if v∈bits S P then -1 else 1

theorem character_mean (S : I → Finset V) (T : Finset I) (v : V) :
    mean T (sign S v)=(-1/2:ℝ)^(incident S T v).card := by
  classical
  induction T using Finset.induction with
  | empty => simp [mean,sign,bits,incident]
  | insert i T hi ih =>
    rw [mean,avg_insert _ _ hi]
    change mean T (fun P => (1/4)*sign S v P+(3/4)*sign S v (insert i P))=_
    by_cases vhit : v∈S i
    · have change_sign {P : Finset I} (hp : P⊆T) : sign S v (insert i P) = - sign S v P := by
        have out : i∉P := fun h => hi (hp h)
        have delta : bits S (insert i P)=S i ∆ bits S P := fold_insert out
        by_cases h : v∈bits S P <;> simp [sign,delta,mem_symmDiff,vhit,h]
      have lin := mean_linear T (1/4) (-3/4) (sign S v) (sign S v)
      rw [mean_congr T (g:=fun P => 1/4*sign S v P+(-3/4)*sign S v P)
        (fun P hp => by rw [change_sign hp];ring),lin,ih]
      have idx : incident S (insert i T) v=insert i (incident S T v) := by simp [incident,filter_insert,vhit]
      have out : i∉incident S T v := fun h => hi (mem_filter.mp h).1
      rw [idx,card_insert_of_notMem out,pow_succ]
      ring
    · have same {P : Finset I} (hp : P⊆T) : sign S v (insert i P)=sign S v P := by
        have delta : bits S (insert i P)=S i ∆ bits S P := fold_insert (fun h => hi (hp h))
        simp [sign,delta,mem_symmDiff,vhit]
      rw [mean_congr T (g:=sign S v) (fun P hp => by rw [same hp];ring),ih]
      simp [incident,filter_insert,vhit]

end Green51RowPacking

#print axioms Green51RowPacking.mean_const
#print axioms Green51RowPacking.mean_linear
#print axioms Green51RowPacking.mean_congr
#print axioms Green51RowPacking.mean_sums
#print axioms Green51RowPacking.character_mean
