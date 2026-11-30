import Green39RepulsiveGapProduct
import Green39AdaptiveDirectionEvent

/-! # A one-sided bound uniform over every progression direction -/

open Finset Real Green39RepulsiveGapProduct Green39WeightedSubsetAverage Green39GapConditioning
open Green39ForcedBernoulliSampling Green39AdaptiveDirectionEvent Green39DirectedGapMarks
open Green39ExceptionalWindowPairs Green39DirectionVacancyMoments Green39ProgressionWindowGeometry
open scoped Classical Pointwise

namespace Green39AllDirectionsVacancy

variable {p : ℕ} [Fact p.Prime]

theorem one_direction {s t : ℝ} (norm : s+t=1) (sp : 0 ≤ s) (tp : 0 ≤ t)
    {m : ℕ} (room : m<p) (d : ZMod p) (nz : d≠0) :
    avg s t univ (fun A : Finset (ZMod p) => Green39IndependentHitting.mark (A+progression d m=univ))
      ≤ exp (-(p*(s*t^m))) := by
  let B := fun a : ZMod p => window a d m
  have h := product_bound norm sp tp B (fun a => away a nz room)
    (forward m d) univ
  have eq (a : ZMod p) : (B a).card=m := size a nz room
  simp only [eq,prod_const,card_univ,ZMod.card] at h
  have comparison := avg_mono sp tp (univ : Finset (ZMod p))
    (f:=fun A => Green39IndependentHitting.mark (A+progression d m=univ))
    (g:=fun A => Green39IndependentHitting.mark (clearOn B univ A)) (by
      intro A _
      by_cases yes : A+progression d m=univ
      · have present : A.Nonempty := by
          by_contra! emp
          rw [emp,empty_add] at yes
          exact univ_nonempty.ne_empty yes.symm
        have all : clearOn B univ A := fun a _ => ((physical nz present).mpr yes) a
        simp [Green39IndependentHitting.mark,yes,all]
      · simpa [Green39IndependentHitting.mark,yes] using Green39IndependentHitting.nonneg_mark (clearOn B univ A))
  apply (comparison.trans h).trans
  have t1 : t≤1 := by linarith
  have st : s*t^m≤1 := (mul_le_mul_of_nonneg_left (pow_le_one₀ tp t1) sp).trans (by linarith)
  have b : 1-s*t^m ≤ exp (-(s*t^m)) := by linarith only [add_one_le_exp (-(s*t^m))]
  have pw := pow_le_pow_left₀ (sub_nonneg.mpr st) b p
  exact pw.trans_eq (by rw [←exp_nat_mul];congr 1;ring)

theorem all_directions {s t : ℝ} (norm : s+t=1) (sp : 0 ≤ s) (tp : 0 ≤ t)
    {m : ℕ} (room : m<p) :
    avg s t univ (fun A : Finset (ZMod p) => Green39IndependentHitting.mark (wins m A)) ≤
      p*exp (-(p*(s*t^m))) := by
  let f := fun (d : ZMod p) (A : Finset (ZMod p)) => Green39IndependentHitting.mark (A+progression d m=univ)
  let D := directions p
  have union := avg_mono sp tp (univ : Finset (ZMod p))
    (f:=fun A => Green39IndependentHitting.mark (wins m A)) (g:=fun A => ∑ d∈D,f d A) (by
      intro A _
      by_cases yes : wins m A
      · obtain ⟨d,nz,full⟩ := yes
        have hd : d∈D := mem_erase.mpr ⟨nz,mem_univ d⟩
        have one := single_le_sum (fun x (_ : x∈D) => Green39IndependentHitting.nonneg_mark (A+progression x m=univ)) hd
        simpa [Green39IndependentHitting.mark,full,show wins m A from ⟨d,nz,full⟩,f] using one
      · simpa [f,Green39IndependentHitting.mark,yes] using
          sum_nonneg (s:=D) (fun d _ => Green39IndependentHitting.nonneg_mark (A+progression d m=univ)))
  apply union.trans
  have swap : avg s t univ (fun A => ∑ d∈D,f d A)=∑ d∈D,avg s t univ (f d) := by
    unfold avg;simp_rw [mul_sum];rw [sum_comm]
  rw [swap]
  have each := sum_le_sum (s:=D) (g:=fun _ => exp (-(p*(s*t^m))))
    (fun d hd => one_direction norm sp tp room d (mem_erase.mp hd).1)
  have card : D.card≤p := by simpa only [card_univ,ZMod.card] using
    (card_le_card (show D⊆(univ : Finset (ZMod p)) from subset_univ _))
  exact each.trans (by simpa only [sum_const,nsmul_eq_mul] using
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (exp_pos _).le)

#print axioms one_direction
#print axioms all_directions

end Green39AllDirectionsVacancy
