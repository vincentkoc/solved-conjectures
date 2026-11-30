import Green39SpacingSampleTrim
import Green39SpacingEdgeCoordinates
import Green39SeparatedGapProbability

/-! # Finite probability bounds for trimmed puncture tests -/

open Finset Real Green39HoleGapMarginal Green39SpacingEdgeCoordinates
open Green39SpacingSampleTrim Green39UniformSpacingApproximation
open scoped Classical

namespace Green39TrimmedTupleBounds

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def samples (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :=
  (univ : Finset I).finsuppAntidiag n

noncomputable def keys (σ : I ≃ I) (m t : ℕ) (f : I →₀ ℕ) : Finset I :=
  univ.filter fun i => obstruction m t (f i) (f (σ i))

omit [DecidableEq I] in
theorem mem_keys {σ : I ≃ I} {m t : ℕ} {f : I →₀ ℕ} {i : I} :
    i∈keys σ m t f ↔ obstruction m t (f i) (f (σ i)) := by simp [keys]

noncomputable def rawCount (σ : I ≃ I) (n m t : ℕ) (S : Finset I) :=
  ((samples I n).filter fun f => S⊆keys σ m t f).card

noncomputable def trimCount (σ : I ≃ I) (n m t : ℕ) (S : Finset I) :=
  ((samples I n).filter fun f => S⊆trim σ (keys σ m t f)).card

noncomputable def decay (k n : ℕ) := exp (-((k-1:ℕ):ℝ)/(k+n-1:ℕ))
noncomputable def intensity (k n m t : ℕ) :=
  let r := decay k n
  r^m+r^(m-1)-r^(m+t)
noncomputable def err (k n m t j : ℕ) :=
  3^j*(decay k n^(j*(m-1))*penalty (k+n-1) (k-1) (j*(m+t)))
def adjacent (k n m t j : ℕ) :=
  4*2^(j-1)*tail k n (2*m-t-2+(j-1)*(m-1))

theorem raw_error [Nonempty I] {σ : I ≃ I} {n m t : ℕ} {S : Finset I} (sep : separate σ S)
    (inside : t < m) (room : S.card*(m+t) < n) :
    |(rawCount σ n m t S:ℝ)/(tail (Fintype.card I) n 0:ℝ)-
        intensity (Fintype.card I) n m t ^ S.card| ≤ err (Fintype.card I) n m t S.card := by
  have h := Green39SeparatedGapProbability.finite_error (pair σ S sep) n m t Fintype.card_pos inside
    (by simpa only [Fintype.card_coe] using room)
  have eqn (f : I →₀ ℕ) : (∀ i : S, obstruction m t (f ((pair σ S sep) (.inl i)))
      (f ((pair σ S sep) (.inr i)))) ↔ S⊆keys σ m t f := by
    exact ⟨fun h i hi => mem_keys.mpr (h ⟨i,hi⟩),fun h i => mem_keys.mp (h i.2)⟩
  simpa only [eqn,Fintype.card_coe,rawCount,samples,err,intensity,decay] using h

theorem trim_le (σ : I ≃ I) (n m t : ℕ) (S : Finset I) :
    trimCount σ n m t S ≤ rawCount σ n m t S := by
  apply card_le_card
  intro f hf
  obtain ⟨mem,h⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨mem,fun i hi => (mem_filter.mp (h hi)).1⟩

theorem zero {σ : I ≃ I} {S : Finset I} (near : ¬separate σ S) (n m t : ℕ) :
    trimCount σ n m t S = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro f hf
  have inc := (mem_filter.mp hf).2
  exact near (fun i hi next => separated σ _ (inc hi) (inc next))

theorem loss [Nonempty I] {σ : I ≃ I} {n m t : ℕ} {S : Finset I} (apart : distant σ S) (inside : t < m) :
    rawCount σ n m t S ≤ trimCount σ n m t S + S.card * adjacent (Fintype.card I) n m t S.card := by
  have loss₀ := joint_loss σ (samples I n) (keys σ m t) S
  apply loss₀.trans
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i∈S, adjacent (Fintype.card I) n m t S.card := by
      apply sum_le_sum
      intro i hi
      let e := touching σ S apart i hi
      have sub : ((samples I n).filter (fun f => S⊆keys σ m t f ∧ σ i∈keys σ m t f)) ⊆
          (samples I n).filter (fun f => Green39TouchingGapTests.event m t e f) := by
        intro f hf
        obtain ⟨mem,allkeys,extra⟩ := mem_filter.mp hf
        refine mem_filter.mpr ⟨mem,mem_keys.mp (allkeys hi),mem_keys.mp extra,?_⟩
        intro j
        exact mem_keys.mp (allkeys (mem_erase.mp j.2).2)
      have bd := Green39TouchingGapTests.upper e n m t inside
      exact (card_le_card sub).trans (by simpa only [adjacent,samples,Fintype.card_coe,card_erase_of_mem hi] using bd)
    _ = _ := by simp

#print axioms raw_error
#print axioms trim_le
#print axioms zero
#print axioms loss

end Green39TrimmedTupleBounds
