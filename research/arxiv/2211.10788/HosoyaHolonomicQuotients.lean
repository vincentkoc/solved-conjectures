import HosoyaQuotientShiftObstruction
import HosoyaProductShiftSpace
import HosoyaRationalPolynomialClearing

/-! Polynomial-coefficient recurrences for ratios of products of affine
samples on both canonical Hosoya diagonals. -/
namespace Arxiv.«2211.10788».HosoyaQuotients
open Finset Filter Polynomial HosoyaAffineAlgebra
open scoped Classical
noncomputable section

def relation (f : ℕ→ℚ) (D : ℕ) (P : ℕ→ℚ[X]) (t : ℕ) : Prop :=
  (∑ j∈range D, (P j).eval (t:ℚ)*f (t+j))+(P D).eval (t:ℚ)*f (t+D)=0

def PRecursive (f : ℕ→ℚ) : Prop := ∃ D : ℕ,∃ P : ℕ→ℚ[X],P D≠0 ∧ ∀ᶠ t : ℕ in atTop,relation f D P t

theorem finite_relation_zeros (A B : List AffineSite) (nonempty : B≠[])
    (reduced : ∀ u∈B,u∉A) (stepsA : ∀ u∈A,0<u.step) (stepsB : ∀ u∈B,0<u.step)
    (D : ℕ) (P : ℕ→ℚ[X]) (nz : P D≠0) :
    {t : ℕ | relation (quotient A B) D P t}.Finite := by
  obtain ⟨b,bp,Q,clear⟩ := clear_polynomials P D
  have lead : Q D≠0 := by
    intro z
    have q := clear D le_rfl
    rw [z,Polynomial.map_zero] at q
    have br : (b:ℚ)≠0 := by exact_mod_cast bp
    exact (mul_ne_zero (C_ne_zero.mpr br) nz) q.symm
  obtain ⟨z,hz⟩ := eventually_atTop.mp (eventual_shift_obstruction A B nonempty reduced stepsA stepsB D _ lead)
  apply (Set.finite_lt_nat z).subset
  intro t h
  by_contra! large
  change ¬t<z at large
  apply hz t (by omega) (fun j => (Q j).eval (t:ℤ))
  have rel := h
  change relation (quotient A B) D P t at rel
  unfold relation at rel
  have ident (j : ℕ) (hj : j≤D) := eval_clear (clear j hj) t
  calc
    _ = (b:ℚ)*((∑ j∈range D,(P j).eval (t:ℚ)*quotient A B (t+j))+
                  (P D).eval (t:ℚ)*quotient A B (t+D)) := by
      rw [mul_add,mul_sum,ident D le_rfl,mul_assoc]
      congr 1
      apply sum_congr rfl
      intro j jD
      rw [ident j (mem_range.mp jD).le,mul_assoc]
    _ = 0 := by rw [rel,mul_zero]

theorem quotient_pRecursive_iff (A B : List AffineSite)
    (reduced : ∀ u∈B,u∉A) (stepsA : ∀ u∈A,0<u.step) (stepsB : ∀ u∈B,0<u.step) :
    PRecursive (quotient A B) ↔ B=[] := by
  constructor
  · rintro ⟨D,P,nz,ev⟩
    by_contra ne
    have fin := finite_relation_zeros A B ne reduced stepsA stepsB D P nz
    obtain ⟨z,hz⟩ := fin.bddAbove
    obtain ⟨t,both⟩ := (ev.and (eventually_ge_atTop (z+1))).exists
    have := hz both.1
    omega
  · rintro rfl
    obtain ⟨D,c,top,ok⟩ := integer_recurrence A
    refine ⟨D,fun j => C (c j:ℚ),C_ne_zero.mpr (by exact_mod_cast top),Eventually.of_forall ?_⟩
    intro t
    have q : quotient A [] = fun n => (values A n:ℚ) := by
      funext n;unfold quotient;rw [show values [] n=1 by rfl];simp
    rw [q]
    simp only [relation,eval_C]
    exact_mod_cast ok t

/-- In particular, reciprocals of the upstream sequence itself have
only finitely many hits on any fixed nonzero polynomial recurrence. -/
theorem upper_reciprocal_relation_zeros (D : ℕ) (P : ℕ→ℚ[X]) (nz : P D≠0) :
    {t : ℕ | relation (fun j => (lucasFibonacciSum (j+2):ℚ)⁻¹) D P t}.Finite := by
  let u : AffineSite := ⟨.upper,0,1⟩
  have res := finite_relation_zeros [] [u] (by simp) (by simp) (by simp) (by simp [u]) D P nz
  have id : quotient [] [u]=fun j => (lucasFibonacciSum (j+2):ℚ)⁻¹ := by
    funext j;simp [quotient,values,u,AffineSite.value,HosoyaNeighbor.value]
  rw [id] at res
  exact res

/-- The same finite-zero conclusion at every natural index of the exact
upstream sequence, including the two initial values. -/
theorem canonical_reciprocal_relation_zeros (D : ℕ) (P : ℕ→ℚ[X]) (nz : P D≠0) :
    {t : ℕ | relation (fun j => (lucasFibonacciSum j:ℚ)⁻¹) D P t}.Finite := by
  let R (j : ℕ) := (P j).comp (X+C 2)
  have nz' : R D≠0 := comp_X_add_C_ne_zero_iff.mpr nz
  have fin := upper_reciprocal_relation_zeros D R nz'
  obtain ⟨z,hz⟩ := fin.bddAbove
  apply (Set.finite_le_nat (z+2)).subset
  intro t ht
  by_cases small : t<2
  · change t≤z+2;omega
  let s := t-2
  have st : s+2=t := by dsimp [s];omega
  have h : relation (fun j => (lucasFibonacciSum (j+2):ℚ)⁻¹) D R s := by
    change relation (fun j => (lucasFibonacciSum j:ℚ)⁻¹) D P t at ht
    rw [←st] at ht
    simpa only [relation,R,eval_comp,eval_add,eval_X,eval_C,Nat.cast_add,Nat.cast_ofNat,
      Nat.add_right_comm s _ 2] using ht
  have bound := hz h
  change t≤z+2
  omega

#print axioms canonical_reciprocal_relation_zeros

#print axioms finite_relation_zeros
#print axioms quotient_pRecursive_iff
#print axioms upper_reciprocal_relation_zeros
end
end Arxiv.«2211.10788».HosoyaQuotients
