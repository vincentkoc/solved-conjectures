import Green51FiniteProductTests
import Green51PrimeSampleWeights
import Green51PrimeTupleRealizations

/-! # One-index and two-index failure probabilities for reciprocal-weighted prime samples -/

open scoped Pointwise

namespace Green51PrimeTupleSpectra

open Finset
open scoped Classical BigOperators

noncomputable def alarm {r X : ℕ} (x : Fin r→↥X.primesLE) (i j : Fin r) : ℝ :=
  if i=j then if (x i).val≤testCutoff r then 1 else 0
  else if (x i).val≤(x j).val ∧ (x j).val≤(x i).val^(r+1) then 1 else 0

theorem alarm_nonneg {r X : ℕ} (x : Fin r→↥X.primesLE) (i j : Fin r) : 0≤alarm x i j := by
  unfold alarm
  split_ifs <;> norm_num

theorem mean_alarm {r X : ℕ} (large : 2≤X) (i j : Fin r) :
    expect (sampleWeight X) (fun x => alarm x i j)≤(mass (testCutoff r)+2*(r+1))/mass X := by
  have den := (mass_pos large).le
  by_cases same : i=j
  · subst j
    simp only [alarm,if_true]
    rw [one_test (sampleWeight X) (weight_total large) i
      (fun p => if p.val≤testCutoff r then 1 else 0)]
    apply (small_weight large _).trans
    apply div_le_div_of_nonneg_right _ den
    exact le_add_of_nonneg_right (by positivity)
  · simp only [alarm,if_neg same]
    rw [two_test (sampleWeight X) (weight_total large) same
      (fun p q => if p.val≤q.val ∧ q.val≤p.val^(r+1) then 1 else 0)]
    have sum := sum_le_sum (s:=univ) (fun (p : ↥X.primesLE) _ =>
      mul_le_mul_of_nonneg_left (window_weight large p (r+1)) (weight_nonneg X p))
    rw [←sum_mul,weight_total large,one_mul] at sum
    apply sum.trans
    apply div_le_div_of_nonneg_right _ den
    have nn : 0 ≤ mass (testCutoff r) := sum_nonneg fun _ _ => by positivity
    push_cast
    linarith

theorem alarm_witness {r X : ℕ} (rp : 0<r) (x : Fin r→↥X.primesLE)
    (bad : ¬Captures r (∏ i,(x i).val)) : ∃ i j, alarm x i j=1 := by
  by_contra! none
  apply bad
  refine separated_sample rp _ (fun i => (Nat.mem_primesLE.mp (x i).property).2) ?_ ?_
  · intro i
    by_contra! low
    exact none i i (by simp [alarm,low])
  · intro i j diff le
    by_contra! close
    exact none i j (by simp [alarm,diff,le,close])

end Green51PrimeTupleSpectra

#print axioms Green51PrimeTupleSpectra.alarm
#print axioms Green51PrimeTupleSpectra.alarm_nonneg
#print axioms Green51PrimeTupleSpectra.mean_alarm
#print axioms Green51PrimeTupleSpectra.alarm_witness
