import Green53PhysicalCosetDimensions
import Green53AdmissibleSyndromeWords

/-! # A zero-sum test for a flat in the actual median sumset -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements Green53ExactMedianCaps Green53MedianAffineBlocking
namespace Green53MedianQuotientThreshold
open scoped Classical
local notation "F" => ZMod 2

theorem small_zero_word {n : ℕ} (x : Cube n) (small : (zeros x).card≤1) :
    x=1 ∨ ∃ j : Fin n,x=1+unit_word j := by
  have bin : ∀ z : F,z=0 ∨ z=1 := by decide
  by_cases empty : zeros x=∅
  · left
    funext i
    have ne : x i≠0 := fun e => by
      have mem : i∈zeros x := mem_filter.mpr ⟨mem_univ _,e⟩
      simpa [empty] using mem
    exact (bin _).resolve_left ne
  · obtain ⟨j,hj⟩ := card_eq_one.mp (show (zeros x).card=1 by
      have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty); omega)
    right
    refine ⟨j,funext fun i => ?_⟩
    by_cases same : i=j
    · subst i
      have mem : j∈zeros x := by simp [hj]
      have v := (mem_filter.mp mem).2
      simpa [unit_word,Pi.single_apply,ZModModule.add_self] using v
    · have ne : x i≠0 := fun e => by
        have mem : i∈zeros x := mem_filter.mpr ⟨mem_univ _,e⟩
        simpa [hj,same] using mem
      simpa [unit_word,Pi.single_apply,Ne.symm same] using (bin _).resolve_left ne

theorem sum_columns {n : ℕ} (g : Frame n) : (∑ j,column g j)=g.symm 1 := by
  have base : ∑ j : Fin n,unit_word j=(1 : Cube n) := by funext i; simp [unit_word,Finset.sum_apply,Pi.single_apply]
  simpa [column,←map_sum] using congrArg g.symm base

theorem flat_of_closed_trials {n d K : ℕ} {b : Fin K→Frame n} (good : exact_caps b)
    (Q : Cube n→ₗ[F] Cube d) (onto : Function.Surjective Q) (a : Cube d) (nz : a≠0)
    (trial : ∀ i,word_ok a (fun j => Q (column (b i) j))) (c : Fin K→Cube n)
    (T : Finset (Cube n)) (small : 2*T.card<2^(n/4)) : n-d≤double_dimension b c T := by
  rw [median_dimension]
  apply missing_dimension
  intro hits
  obtain ⟨y,om,qa⟩ := hits Q onto a
  apply (mem_filter.mp om).2
  apply (exact_sumset good c _ (Nat.le_add_right ..) T small y).mpr
  intro i
  by_contra! no
  have size : (zeros (b i y)).card≤1 := by omega
  have centre : Q ((b i).symm 1)=0 := by rw [←sum_columns,map_sum]; exact (trial i).1
  rcases small_zero_word (b i y) size with all|⟨j,one⟩
  · have e : y=(b i).symm 1 := by simpa using congrArg (b i).symm all
    exact nz (qa ▸ e ▸ centre)
  · have e : y=(b i).symm 1+column (b i) j := by
      apply (b i).injective
      simpa [column] using one
    have eqn := qa
    rw [e,map_add,centre,zero_add] at eqn
    exact (trial i).2 j eqn

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.small_zero_word
#print axioms Green53MedianQuotientThreshold.sum_columns
#print axioms Green53MedianQuotientThreshold.flat_of_closed_trials
