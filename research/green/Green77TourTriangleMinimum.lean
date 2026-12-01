import Green77CyclicEarProfile

/-! The cyclic area bound concerns the original unsigned minimum over
all distinct triples. A cyclic enumeration supplies a genuine triple at
each visit for every order of at least three distinct points. -/

open Finset EuclideanGeometry Green77ChordTurnPerimeter Green77EarChordIdentity
  Green77EarProductMeans Green77CyclicEarProfile
open scoped EuclideanGeometry

namespace Green77TourTriangleMinimum

def next {n : ℕ} : Equiv.Perm (ZMod n) := Equiv.addRight 1

theorem neighbors {n : ℕ} (hn : 3≤n) (i : ZMod n) :
    next i≠i ∧ next.symm i≠i ∧ next i≠next.symm i := by
  have nz (j : ℕ) (hj : 0<j) (hjn : j<n) : (j:ZMod n)≠0 := by
    intro h
    exact (Nat.not_le_of_lt hjn) (Nat.le_of_dvd hj ((CharP.cast_eq_zero_iff (ZMod n) n j).1 h))
  have one : (1:ZMod n)≠0 := by exact_mod_cast nz 1 (by decide) (by omega)
  have two : (2:ZMod n)≠0 := by exact_mod_cast nz 2 (by decide) (by omega)
  simp only [next, Equiv.addRight_symm]
  change i+1≠i ∧ i + -1≠i ∧ i+1≠i + -1
  constructor
  · intro h
    apply one
    linear_combination h
  constructor
  · intro h
    apply one
    linear_combination -h
  · intro h
    apply two
    linear_combination h

theorem min_nonnegative (S : Finset ℝ²) : 0≤Erdos507.minTriangleArea S := by
  apply Real.sInf_nonneg
  rintro _ ⟨_,_,_,rfl⟩
  exact abs_nonneg _

theorem min_le_ear {n : ℕ} (hn : 3≤n) (S : Finset ℝ²) (p : ZMod n → ℝ²)
    (inj : Function.Injective p) (mem : ∀ i,p i∈S) (i : ZMod n) :
    Erdos507.minTriangleArea S ≤ area next p i := by
  obtain ⟨hnx,hpr,hd⟩ := neighbors hn i
  let t : Fin 3 → ℝ² := ![p (next i),p (next.symm i),p i]
  have ti : Function.Injective t := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (hd (inj h)) | exact False.elim (hd (inj h.symm)) | exact False.elim (hnx (inj h)) | exact False.elim (hnx (inj h.symm)) | exact False.elim (hpr (inj h)) | exact False.elim (hpr (inj h.symm))
  have tm (j : Fin 3) : t j ∈ S := by fin_cases j <;> exact mem _
  exact csInf_le ⟨0,by rintro _ ⟨_,_,_,rfl⟩; exact abs_nonneg _⟩ ⟨t,ti,tm,rfl⟩

theorem profile {n : ℕ} [NeZero n] (hn : 3≤n) (S : Finset ℝ²) (p : ZMod n → ℝ²)
    (inj : Function.Injective p) (mem : ∀ i,p i∈S) :
    (2*Erdos507.minTriangleArea S)^2 ≤
      (mean (fun j => ‖edge next p j‖))^4*(mean (turn next p))^2*
      (1-mean (fun j => (turn next p j)^2)/4) := by
  obtain ⟨i,h⟩ := ordered next p (fun j => sub_ne_zero.mpr (inj.ne (neighbors hn j).1))
  apply le_trans _ h
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (min_nonnegative S))
    (mul_le_mul_of_nonneg_left (min_le_ear hn S p inj mem i) (by norm_num)) _

end Green77TourTriangleMinimum
