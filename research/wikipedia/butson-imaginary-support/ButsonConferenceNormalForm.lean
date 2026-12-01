import ButsonImaginaryGap
import ButsonConferenceLift

/-! Equality in the imaginary-entry bound is equivalent to a real symmetric conference matrix. -/

set_option pp.fullNames true

open Finset Matrix Complex
namespace ButsonHadamardMatrix.ImaginarySupport

private noncomputable def reorder {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (f : Equiv.Perm (Fin n))
    (s : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := fun i j => (s i:ℂ)*M i (f j)

private theorem reordered_butson {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hm : IsButsonHadamard 4 M)
    (f : Equiv.Perm (Fin n)) (s : Fin n → ℝ) (sign : ∀ i, s i=1 ∨ s i= -1) :
    IsButsonHadamard 4 (reorder M f s) := by
  refine ⟨by decide,?_,?_⟩
  · intro i j
    rcases sign i with h|h <;> norm_num [reorder,mul_pow,h,hm.2.1]
  · ext i k
    change ∑ j, reorder M f s i j*star (reorder M f s k j)=(n:ℂ)*(if i=k then 1 else 0)
    have pair (j : Fin n) : reorder M f s i j*star (reorder M f s k j) =
        ((s i:ℂ)*(s k:ℂ))*(M i (f j)*star (M k (f j))) := by
      simp only [reorder,star_mul,Complex.star_def,Complex.conj_ofReal]
      ring
    simp_rw [pair]
    rw [←mul_sum,Equiv.sum_comp f (fun j => M i j*star (M k j)),lift_row_dot hm]
    by_cases e : i=k
    · subst k; rcases sign i with h|h <;> simp [h]
    · simp [e]

/-- In the original coordinates a minimizer becomes C+iI by a column permutation
and real row signs alone. -/
theorem conference_normal_form {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (big : 2<n) (att : imaginaryCount M=n) :
    ∃ (f : Equiv.Perm (Fin n)) (s : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ),
      (∀ i, s i=1 ∨ s i= -1) ∧ Conference C ∧
      ∀ i j, (s i:ℂ)*M i (f j)=liftConference C i j := by
  obtain ⟨f,hf⟩ := (count_eq_order_iff hm hn big).mp att
  let s (i : Fin n) := (M i (f i)).im
  have diag (i : Fin n) : M i (f i)=I ∨ M i (f i)= -I := by
    have non : (M i (f i)).im≠0 := (mem_filter.mp (show f i∈entries M i by rw [hf]; simp)).2
    rcases fourth_values (hm.2.1 i (f i)) with a|a|a|a <;> simp_all
  have sg (i : Fin n) : s i=1 ∨ s i= -1 := by
    rcases diag i with a|a <;> simp [s,a]
  let H := reorder M f s
  have hi (i : Fin n) : H i i=I := by rcases diag i with a|a <;> simp [H,reorder,s,a]
  have off (i j : Fin n) (ne : i≠j) : H i j=1 ∨ H i j= -1 := by
    have real : (M i (f j)).im=0 := by
      by_contra h
      have mem : f j∈entries M i := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [hf,mem_singleton] at mem
      exact ne (f.injective mem.symm)
    have old : M i (f j)=1 ∨ M i (f j)= -1 := by
      rcases fourth_values (hm.2.1 i (f j)) with a|a|a|a <;> simp_all
    rcases old with a|a <;> rcases sg i with b|b <;> simp [H,reorder,a,b]
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j => (H i j).re
  have d (i : Fin n) : C i i=0 := by simp [C,hi]
  have signs (i j : Fin n) (e : i≠j) : C i j=1 ∨ C i j= -1 := by
    rcases off i j e with a|a <;> simp [C,a]
  have same : H=liftConference C := by
    ext i j
    by_cases e : i=j
    · subst j; simp [liftConference,hi,d]
    · rcases off i j e with a|a <;> simp [liftConference,C,e,a]
  refine ⟨f,s,C,sg,conference_of_lift d signs (same ▸ reordered_butson hm f s sg),?_⟩
  exact fun i j => congrFun (congrFun same i) j

theorem attainable_iff_conference {n b : ℕ} (hn : n=4*b+2) (big : 2<n) :
    (∃ M : Matrix (Fin n) (Fin n) ℂ, IsButsonHadamard 4 M ∧ imaginaryCount M=n) ↔
    ∃ C : Matrix (Fin n) (Fin n) ℝ, Conference C := by
  constructor
  · rintro ⟨M,hm,att⟩
    obtain ⟨_,_,C,_,hc,_⟩ := conference_normal_form hm hn big att
    exact ⟨C,hc⟩
  · rintro ⟨C,hc⟩
    exact ⟨liftConference C,lift_of_conference hc,by simp [imaginaryCount,lift_entries]⟩

end ButsonHadamardMatrix.ImaginarySupport

#print axioms ButsonHadamardMatrix.ImaginarySupport.conference_normal_form
#print axioms ButsonHadamardMatrix.ImaginarySupport.attainable_iff_conference
