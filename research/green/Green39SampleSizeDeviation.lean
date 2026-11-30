import Green39ForcedBernoulliSampling
import Green39IndependentHitting

/-! # Finite sampling-size concentration for independent binary coordinates -/

open Finset Green39WeightedSubsetAverage Green39ForcedBernoulliSampling Green39IndependentHitting
open scoped Classical

namespace Green39SampleSizeDeviation

variable {X : Type*} [DecidableEq X]

theorem variance {s t : ℝ} (norm : s+t=1) (V : Finset X) :
    avg s t V (fun A => ((A.card:ℝ)-V.card*s)^2)=V.card*s*t := by
  induction V using Finset.induction_on with
  | empty => simp
  | insert x V away ih =>
    rw [avg_insert s t away]
    have row (A : Finset X) (sub : A⊆V) :
        t*((A.card:ℝ)-(insert x V).card*s)^2+s*(((insert x A).card:ℝ)-(insert x V).card*s)^2=
          1*((A.card:ℝ)-V.card*s)^2+(s*t)*1 := by
      have out : x∉A := fun h => away (sub h)
      rw [card_insert_of_notMem away,card_insert_of_notMem out]
      push_cast
      rw [show t=1-s by linarith only [norm]];ring
    rw [congr_avg _ _ _ row,linear,ih,constant norm,card_insert_of_notMem away]
    push_cast;ring

theorem squared_tail {s t : ℝ} (norm : s+t=1) (sp : 0 ≤ s) (tp : 0 ≤ t) (V : Finset X)
    (P : Finset X → Prop) (d : ℝ) (far : ∀ A⊆V, P A → d^2≤((A.card:ℝ)-V.card*s)^2) :
    d^2*avg s t V (fun A => mark (P A)) ≤ V.card*s*t := by
  have h := avg_mono sp tp V (f:=fun A => d^2*mark (P A)) (g:=fun A => ((A.card:ℝ)-V.card*s)^2) (by
    intro A sub
    by_cases yes : P A
    · simpa [mark,yes] using far A sub yes
    · simp [mark,yes,sq_nonneg])
  rw [variance norm] at h
  have eq := linear s t (d^2) 0 V (fun A => mark (P A)) (fun _ => (0:ℝ))
  simpa only [zero_mul,add_zero] using (show d^2*avg s t V (fun A => mark (P A))+0*avg s t V (fun _ => (0:ℝ))≤_
    by rw [←eq];simpa only [zero_mul,add_zero] using h)

#print axioms variance
#print axioms squared_tail

end Green39SampleSizeDeviation
