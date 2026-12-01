import BinaryMatchingStableCounts

/-! The deleted base direction is determined by the total number of vertices. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

open Finset

variable {X Y D : Type*} [Fintype X] [Fintype Y] [Fintype D] [DecidableEq D]

noncomputable def reducedHistogram (a : D) (f : X → D) : D →₀ ℕ :=
  ∑ x, if f x=a then 0 else Finsupp.single (f x) 1

omit [Fintype D] in
theorem histogram_value (a : D) (f : X → D) (b : D) :
    reducedHistogram a f b = if b=a then 0 else Fintype.card {x // f x=b} := by
  classical
  rw [reducedHistogram,Finsupp.finsetSum_apply]
  by_cases h : b=a
  · subst b
    rw [if_pos rfl]
    apply sum_eq_zero
    intro x _
    by_cases e : f x=a <;> simp [e]
  · rw [if_neg h,Fintype.card_subtype]
    calc
      _ = ∑ x : X, if f x=b then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases e : f x=a <;> simp [e,Finsupp.single_apply,Ne.symm h]
      _ = _ := by simp

theorem total_fibers (g : X → D) :
    (∑ x : D,Fintype.card {i // g i=x}) = Fintype.card X :=
  Fintype.card_sigma.symm.trans (Fintype.card_congr (Equiv.sigmaFiberEquiv g))

theorem histogram_iff (a : D) (f : X → D) (v : Y → D)
    (total : Fintype.card X=2*Fintype.card Y) :
    reducedHistogram a f = 2 • reducedHistogram a v ↔
      ∀ b, Fintype.card {x // f x=b}=2*Fintype.card {i // v i=b} := by
  classical
  constructor
  · intro eq
    have same (b : D) (hb : b ≠ a) :
        Fintype.card {x // f x=b}=2*Fintype.card {i // v i=b} := by
      have h := DFunLike.congr_fun eq b
      simpa [Finsupp.smul_apply,histogram_value,hb,nsmul_eq_mul] using h
    intro b
    by_cases hb : b=a
    · subst b
      have diff : (∑ b ∈ univ.erase a,Fintype.card {x // f x=b}) =
          2*∑ b ∈ univ.erase a,Fintype.card {i // v i=b} := by
        rw [mul_sum]
        exact sum_congr rfl (fun b hb => same b (ne_of_mem_erase hb))
      have p := sum_erase_add univ (fun b => Fintype.card {x // f x=b}) (mem_univ a)
      have q := sum_erase_add univ (fun b => Fintype.card {i // v i=b}) (mem_univ a)
      have p := p.trans (total_fibers f)
      have q := q.trans (total_fibers v)
      omega
    · exact same b hb
  · intro h
    ext b
    by_cases hb : b=a <;> simp [Finsupp.smul_apply,histogram_value,hb,h]

#print axioms Arxiv.«2607.08630».ProfileCounts.histogram_iff

end Arxiv.«2607.08630».ProfileCounts
