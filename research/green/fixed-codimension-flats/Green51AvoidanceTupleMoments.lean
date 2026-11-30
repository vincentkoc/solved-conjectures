import Mathlib

/-! # First and second moments of the number of sets avoided by a uniform tuple -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset
open scoped Classical
variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]

noncomputable def clean (k : ℕ) (s : Finset X) : Finset (Fin k → X) :=
  Fintype.piFinset fun _ => sᶜ

noncomputable def witnesses (s : I → Finset X) {k : ℕ} (a : Fin k → X) :=
  univ.filter fun f => a∈clean k (s f)

theorem tuple_count (k : ℕ) (s : Finset X) : (clean k s).card=sᶜ.card^k := by
  simp [clean]

theorem pair_count (k : ℕ) (s t : Finset X) :
    (clean k s∩clean k t).card=(s∪t)ᶜ.card^k := by
  rw [← tuple_count]
  congr 1
  ext a
  simp only [mem_inter,clean,Fintype.mem_piFinset,mem_compl,mem_union,not_or]
  constructor
  · rintro ⟨h,g⟩ i
    exact ⟨h i,g i⟩
  · intro h
    exact ⟨fun i => (h i).1,fun i => (h i).2⟩

theorem first_count (k : ℕ) (s : I → Finset X) :
    ∑ a : Fin k → X,(witnesses s a).card=∑ f : I,(s f)ᶜ.card^k := by
  simp only [witnesses,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [← tuple_count]
  simp

theorem second_count (k : ℕ) (s : I → Finset X) :
    ∑ a : Fin k → X,(witnesses s a).card^2=∑ f : I,∑ g : I,(s f∪s g)ᶜ.card^k := by
  classical
  let ind (a : Fin k → X) (f : I) := if a∈clean k (s f) then 1 else (0:ℕ)
  have counts (a : Fin k → X) : (witnesses s a).card=∑ f,ind a f := card_filter ..
  simp_rw [counts,pow_two,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  rw [← pair_count]
  have term (a : Fin k → X) : ind a f*ind a g=(if a∈clean k (s f)∩clean k (s g) then 1 else 0) := by
    by_cases hf : a∈clean k (s f) <;> by_cases hg : a∈clean k (s g) <;> simp [ind,hf,hg]
  simp_rw [term]
  simp
  congr 1
  ext a
  simp

theorem missed_fraction {W : Type*} [Fintype W] [Nonempty W] (w : W → ℕ) {μ e : ℝ} (pos : 0<μ)
    (first : ∑ a : W,(w a:ℝ)=Fintype.card W*μ)
    (second : ∑ a : W,(w a:ℝ)^2≤ Fintype.card W*μ^2*(1+e)) :
    ((univ.filter fun a : W => w a=0).card:ℝ)/(Fintype.card W)≤ e := by
  classical
  have bound : ∑ a : W,(if w a=0 then μ^2 else (0:ℝ))≤∑ a : W,((w a:ℝ)-μ)^2 := by
    apply sum_le_sum
    intro a _
    by_cases h : w a=0 <;> simp [h,sq_nonneg]
  rw [← sum_filter] at bound
  simp only [sum_const,nsmul_eq_mul] at bound
  have expand : ∑ a : W,((w a:ℝ)-μ)^2 =
      (∑ a : W,(w a:ℝ)^2)-2*μ*(∑ a : W,(w a:ℝ))+(Fintype.card W)*μ^2 := by
    simp_rw [show ∀ a : W, ((w a:ℝ)-μ)^2=(w a:ℝ)^2-(2*μ)*(w a:ℝ)+μ^2 by intro a;ring]
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum]
    simp
  rw [expand,first] at bound
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α:=W))).mpr
  apply (le_of_mul_le_mul_right _ (sq_pos_of_pos pos))
  nlinarith only [bound,second]

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.tuple_count
#print axioms Green51FixedCodimensionFlats.pair_count
#print axioms Green51FixedCodimensionFlats.first_count
#print axioms Green51FixedCodimensionFlats.second_count
#print axioms Green51FixedCodimensionFlats.missed_fraction
