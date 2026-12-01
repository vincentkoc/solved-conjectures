import ButsonSupportRows

/-! A real matrix plus an imaginary diagonal is fourth-root Hadamard exactly in
the symmetric conference case, when its real pattern has the conference signs. -/

set_option pp.fullNames true

open Finset Matrix Complex
namespace ButsonHadamardMatrix.ImaginarySupport

def Conference {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, C i i=0) ∧ (∀ i j, i≠j → C i j=1 ∨ C i j= -1) ∧
  C.transpose=C ∧ C*C.transpose = ((n:ℝ)-1) • 1

noncomputable def liftConference {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ := fun i j => (C i j:ℂ) + if i=j then I else 0

private theorem lift_re {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    (∑ j, liftConference C i j*star (liftConference C k j)).re =
    ∑ j, C i j*C k j + (if i=k then 1 else 0) := by
  have h (j : Fin n) : (liftConference C i j*star (liftConference C k j)).re =
      C i j*C k j+(if j=i then (if i=k then 1 else 0) else 0) := by
    by_cases a : i=j <;> by_cases b : k=j <;> by_cases c : i=k <;>
      simp_all [liftConference,Complex.mul_re,Complex.add_re,Complex.add_im,eq_comm]
  simp_rw [Complex.re_sum,h]
  simp [sum_add_distrib]

private theorem lift_im {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    (∑ j, liftConference C i j*star (liftConference C k j)).im = C k i-C i k := by
  have h (j : Fin n) : (liftConference C i j*star (liftConference C k j)).im =
      (if j=i then C k i else 0)-(if j=k then C i k else 0) := by
    by_cases a : i=j <;> by_cases b : k=j <;>
      simp_all [liftConference,Complex.mul_im,Complex.add_re,Complex.add_im,eq_comm]
  simp_rw [Complex.im_sum,h]
  simp [sum_sub_distrib]

theorem lift_row_dot {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 H) (i k : Fin n) :
    ∑ j, H i j*star (H k j)=if i=k then (n:ℂ) else 0 := by
  have h := congrFun (congrFun hm.2.2 i) k
  by_cases e : i=k <;> simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,e] using h

theorem conference_of_lift {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (diag : ∀ i, C i i=0) (signs : ∀ i j, i≠j → C i j=1 ∨ C i j= -1)
    (hm : IsButsonHadamard 4 (liftConference C)) : Conference C := by
  refine ⟨diag,signs,?_,?_⟩
  · ext i k
    have h := lift_im C i k
    rw [lift_row_dot hm] at h
    change C k i=C i k
    split_ifs at h <;> simp at h <;> linarith
  · ext i k
    have h := lift_re C i k
    rw [lift_row_dot hm] at h
    change ∑ j, C i j*C k j=((n:ℝ)-1)*(if i=k then 1 else 0)
    split_ifs at h ⊢ <;> simp at h ⊢ <;> linarith

theorem lift_of_conference {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hc : Conference C) :
    IsButsonHadamard 4 (liftConference C) := by
  obtain ⟨diag,signs,symm,gram⟩ := hc
  refine ⟨by decide,?_,?_⟩
  · intro i j
    by_cases e : i=j
    · subst j; norm_num [liftConference,diag,show I^4=1 by rw [show 4=2*2 by decide,pow_mul,I_sq]; norm_num]
    · rcases signs i j e with v|v <;> norm_num [liftConference,e,v]
  · ext i k
    have a := congrFun (congrFun gram i) k
    have b := congrFun (congrFun symm i) k
    change ∑ j, C i j*C k j=((n:ℝ)-1)*(if i=k then 1 else 0) at a
    change C k i=C i k at b
    change ∑ j, liftConference C i j*star (liftConference C k j) = (n:ℂ)*(if i=k then 1 else 0)
    apply Complex.ext
    · rw [lift_re,a]
      split_ifs <;> simp
    · rw [lift_im,b]
      split_ifs <;> simp

theorem lift_entries {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    entries (liftConference C) i={i} := by
  ext j
  by_cases e : i=j <;> simp [entries,liftConference,e,eq_comm]

end ButsonHadamardMatrix.ImaginarySupport

#print axioms ButsonHadamardMatrix.ImaginarySupport.lift_of_conference
#print axioms ButsonHadamardMatrix.ImaginarySupport.conference_of_lift
