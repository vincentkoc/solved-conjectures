import Green51SubsetCovarianceLinearity

/-! # Bernoulli marks restricted to a finite set of directions -/

open scoped Pointwise

namespace Green51GrowingOmissionLaw
open Finset
open scoped Classical
variable {X Y : Type*} [DecidableEq Y]

noncomputable def mark (M : Finset X → Finset Y) (i : Y) (A : Finset X) : ℝ :=
  if i∈M A then 1 else 0

theorem mark_antitone {M : Finset X → Finset Y} (hm : Antitone M) (i : Y) :
    Antitone (mark M i) := by
  intro A B sub
  by_cases yes : i∈M B
  · simp [mark,yes,hm sub yes]
  · simp [mark,yes]; split <;> norm_num

theorem count_marks (M : Finset X → Finset Y) (T : Finset Y) (A : Finset X) :
    ((T∩M A).card:ℝ)=∑ i∈T, mark M i A := by
  have eq : T.filter (fun i => i∈M A)=T∩M A := by ext; simp
  rw [←eq,card_filter]
  push_cast
  simp [mark]

theorem insertion_identity (p q : ℝ) (S : Finset X) (M : Finset X → Finset Y)
    (i : Y) (T : Finset Y) (F : Finset Y → ℝ) (mean : expect p S (mark M i)=q) :
    expect p S (fun A => F ((insert i T)∩M A)) -
      expect p S (fun A => (1-q)*F (T∩M A)+q*F (insert i (T∩M A))) =
    cov p S (mark M i) (fun A => F (insert i (T∩M A))-F (T∩M A)) := by
  let W (A : Finset X) := T∩M A
  let D (A : Finset X) := F (insert i (W A))-F (W A)
  have ins : (fun A => F ((insert i T)∩M A)) =
      fun A => F (W A)+mark M i A*D A := by
    funext A
    by_cases h : i∈M A
    · have e : (insert i T)∩M A=insert i (W A) := by ext; simp [W,h] <;> tauto
      simp [e,mark,h,D]
    · have e : (insert i T)∩M A=W A := by ext; simp [W] <;> grind
      simp [e,mark,h]
  have ed : expect p S D = expect p S (fun A => F (insert i (W A))) -
      expect p S (fun A => F (W A)) := by
    have hh := expect_mix p S 1 (-1) (fun A => F (insert i (W A))) (fun A => F (W A))
    simpa [D,sub_eq_add_neg] using hh
  change _ - expect p S (fun A => (1-q)*F (W A)+q*F (insert i (W A)))=cov p S (mark M i) D
  rw [ins,expect_add,expect_mix,cov,mean,ed]
  ring

end Green51GrowingOmissionLaw

#print axioms Green51GrowingOmissionLaw.mark_antitone
#print axioms Green51GrowingOmissionLaw.count_marks
#print axioms Green51GrowingOmissionLaw.insertion_identity
