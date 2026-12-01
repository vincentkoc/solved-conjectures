import BinaryMatchingBinomialCounts

/-! At the highest possible binomial order, every occupied coset is a single switch. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

open Finset MvPolynomial

variable {A D : Type*} [Fintype A]

open Classical in
theorem top_profile (w : A → D →₀ ℕ) (z : A) (hz : w z=0)
    (hw : ∀ x ≠ z, 4 ≤ (w x).degree) (u : D →₀ ℕ) (m : ℕ) (hu : u.degree=4*m) :
    coeff u ((activePolynomial w z)^m) =
      coeff u ((localPolynomial (fun x : {x : A // (w x).degree=4} => w x.val))^m) := by
  rw [activePolynomial,profile_coefficient,profile_coefficient]
  let E := {x : A // x≠z}
  let S := {x : A // (w x).degree=4}
  have four (f : Fin m → E) (h : ∑ i,w (f i).val=u) (i : Fin m) :
      (w (f i).val).degree=4 := by
    have g := congrArg Finsupp.degree h
    rw [map_sum,hu] at g
    have eq : (∑ _i : Fin m,(4:ℕ)) = ∑ i,(w (f i).val).degree := by
      simpa [Nat.mul_comm] using g.symm
    exact ((sum_eq_sum_iff_of_le (fun j _ => hw (f j).val (f j).property)).mp eq i (mem_univ _)).symm
  have nz (x : S) : x.val ≠ z := by
    intro h
    have := x.property
    simp [h,hz] at this
  refine card_bij' (fun f hf i => (⟨(f i).val,four f (mem_filter.mp hf).2 i⟩ : S))
    (fun g _ i => (⟨(g i).val,nz (g i)⟩ : E)) ?_ ?_ ?_ ?_
  · intro f hf
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    exact (mem_filter.mp hf).2
  · intro f hf
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    exact (mem_filter.mp hf).2
  · intro f _
    rfl
  · intro g _
    rfl

#print axioms Arxiv.«2607.08630».ProfileCounts.top_profile

end Arxiv.«2607.08630».ProfileCounts
