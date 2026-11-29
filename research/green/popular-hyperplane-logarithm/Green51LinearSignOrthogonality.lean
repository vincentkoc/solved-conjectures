import Green51OddEdgeErrors

/-! # Orthogonality and inversion for the real signs of linear functionals -/

open scoped Pointwise

open Finset Green50Downsets Green53ParityThreshold Module
open scoped Classical
namespace Green51PopularHyperplanes

noncomputable scoped instance dualFintype (n : ℕ) : Fintype (Dual F (Cube n)) := by
  letI : Finite (Dual F (Cube n)) := Finite.of_injective (fun f : Dual F (Cube n) => (f : Cube n → F)) DFunLike.coe_injective
  exact Fintype.ofFinite _

noncomputable def phase (b : F) : ℝ := if b=0 then 1 else -1

theorem phase_add (b c : F) : phase (b+c)=phase b*phase c := by
  have cases : ∀ u : F, u=0 ∨ u=1 := by decide
  rcases cases b with rfl | rfl <;>
    rcases cases c with rfl | rfl <;> simp [phase,show (1:F)+1=0 by decide]

theorem dual_card (n : ℕ) : Fintype.card (Dual F (Cube n))=2^n := by
  rw [Module.card_eq_pow_finrank (K:=F),Subspace.dual_finrank_eq]
  simp [Cube,Green53ParityThreshold.F]

theorem direction_sum {n : ℕ} (v : Cube n) :
    ∑ χ : Dual F (Cube n), phase (χ v) = if v=0 then (2:ℝ)^n else 0 := by
  by_cases zero : v=0
  · simp [zero,phase,dual_card]
  rw [if_neg zero]
  obtain ⟨i,hi⟩ : ∃ i, v i≠0 := by
    by_contra! all
    exact zero (funext all)
  let p : Dual F (Cube n) := LinearMap.proj i
  have minus : phase (p v) = -1 := if_neg hi
  have swap := Equiv.sum_comp (Equiv.addRight p) (fun χ : Dual F (Cube n) => phase (χ v))
  simp only [Equiv.coe_addRight,LinearMap.add_apply,phase_add,minus,mul_neg_one,sum_neg_distrib] at swap
  linarith

noncomputable def coefficient {n : ℕ} (f : Cube n → ℝ) (χ : Dual F (Cube n)) :=
  ∑ v, f v*phase (χ v)

theorem inversion {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    ∑ χ : Dual F (Cube n), coefficient f χ*phase (χ x) = f x*2^n := by
  simp only [coefficient,Finset.sum_mul,mul_assoc,←phase_add,←map_add]
  rw [Finset.sum_comm]
  simp_rw [←mul_sum,direction_sum]
  rw [sum_eq_single x]
  · simp [ZModModule.add_self (G:=Cube n)]
  · intro y _ ne
    have hn : y+x≠0 := by
      intro h
      have hh := congrArg (fun z : Cube n => z+x) h
      simp [add_assoc,ZModModule.add_self (G:=Cube n)] at hh
      exact ne hh
    simp [hn]
  · simp

end Green51PopularHyperplanes

#print axioms Green51PopularHyperplanes.phase
#print axioms Green51PopularHyperplanes.phase_add
#print axioms Green51PopularHyperplanes.dual_card
#print axioms Green51PopularHyperplanes.direction_sum
#print axioms Green51PopularHyperplanes.coefficient
#print axioms Green51PopularHyperplanes.inversion
