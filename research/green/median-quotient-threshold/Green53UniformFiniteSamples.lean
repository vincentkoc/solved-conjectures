import Green53AffineSetLabels

/-! # Uniform finite frequencies and equal fibres -/

open scoped Pointwise

open Finset
namespace Green53MedianQuotientThreshold
open scoped Classical

noncomputable def mass {Ω : Type*} [Fintype Ω] (P : Ω→Prop) : ℝ :=
  ((univ.filter P).card:ℝ)/Fintype.card Ω

theorem mass_nonneg {Ω : Type*} [Fintype Ω] (P : Ω→Prop) : 0≤ mass P := by
  unfold mass; positivity

theorem mass_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω→Prop) : mass P≤1 := by
  unfold mass
  apply (div_le_one (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Ω))).mpr
  exact_mod_cast (univ.filter P).card_le_univ

theorem count_pull {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] (f : Ω→Λ) (c : ℕ)
    (fib : ∀ w,(univ.filter fun x => f x=w).card=c) (P : Λ→Prop) :
    (univ.filter fun x => P (f x)).card=(univ.filter P).card*c := by
  classical
  let B := univ.filter P
  have counts := sum_card_fiberwise_eq_card_filter (univ : Finset Ω) B f
  simp only [fib,sum_const,smul_eq_mul] at counts
  calc
    _ = (univ.filter fun x => f x∈B).card := by congr 1; ext x; simp [B]
    _ = _ := counts.symm

theorem mass_pull {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] [Nonempty Ω] [Nonempty Λ]
    (f : Ω→Λ) (c : ℕ) (fib : ∀ w,(univ.filter fun x => f x=w).card=c) (P : Λ→Prop) :
    mass (fun x => P (f x))=mass P := by
  classical
  have total : Fintype.card Ω=Fintype.card Λ*c := by
    simpa using count_pull f c fib (fun _ => True)
  unfold mass
  rw [count_pull f c fib P]
  apply (div_eq_div_iff (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card Ω≠0))
    (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card Λ≠0))).mpr
  rw [total,Nat.cast_mul,Nat.cast_mul]
  ring

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.mass
#print axioms Green53MedianQuotientThreshold.mass_nonneg
#print axioms Green53MedianQuotientThreshold.mass_le_one
#print axioms Green53MedianQuotientThreshold.count_pull
#print axioms Green53MedianQuotientThreshold.mass_pull
