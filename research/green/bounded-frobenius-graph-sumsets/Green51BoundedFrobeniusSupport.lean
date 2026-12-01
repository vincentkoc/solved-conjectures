import Green51AdditiveCubicPolynomialGraphs

/-! # Coefficient support form of the polynomial graph threshold -/

open scoped Pointwise

open Filter Finset Polynomial Green51FibreBalance
open scoped Classical Topology

namespace Green51ReducedTrace

def exponents (d : ℕ) : Finset ℕ := range 4 ∪ (range d).image (fun j => 2^(j+2))

theorem admissible_iff_support {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
    (d : ℕ) (P : K[X]) : admissible d P ↔ P.support ⊆ exponents d := by
  classical
  constructor
  · rintro ⟨u,a,b,c,z,rfl⟩ n hn
    by_contra absent
    have low : ¬n<4 := fun h => absent (mem_union_left _ (mem_range.mpr h))
    have high (j : ℕ) (hj : j∈range d) : 2^(j+2)≠n := fun eq => absent (mem_union_right _ (mem_image.mpr ⟨j,hj,eq⟩))
    apply (mem_support_iff.mp hn)
    simp only [polynomial,coeff_add,finset_sum_coeff,coeff_monomial,if_neg (show 3≠n by omega),
      if_neg (show 1≠n by omega),if_neg (show 2≠n by omega),if_neg (show 0≠n by omega),zero_add]
    exact sum_eq_zero (fun j hj => if_neg (high j hj))
  · intro inc
    refine ⟨P.coeff 3,P.coeff 1,P.coeff 2,(fun j => P.coeff (2^(j+2))),P.coeff 0,?_⟩
    have separate : Disjoint (range 4) ((range d).image (fun j => 2^(j+2))) := by
      rw [Finset.disjoint_left]
      intro v small inimage
      obtain ⟨j,_,rfl⟩ := mem_image.mp inimage
      have large : (2:ℕ)^2 ≤ 2^(j+2) := Nat.pow_le_pow_right (by decide) (by omega)
      have sm := mem_range.mp small
      omega
    have inj : Function.Injective (fun j : ℕ => (2:ℕ)^(j+2)) := by
      intro i j eq
      have h := pow_right_injective₀ (by decide : (0:ℕ)<2) (by decide : (2:ℕ)≠1) eq
      omega
    calc P = ∑ n∈P.support,monomial n (P.coeff n) := P.as_sum_support
         _ = ∑ n∈exponents d,monomial n (P.coeff n) :=
           sum_subset inc (fun n _ no => by rw [notMem_support_iff.mp no,monomial_zero_right])
         _ = _ := by
           rw [exponents,sum_union separate,sum_image inj.injOn]
           simp only [polynomial,sum_range_succ,sum_range_zero,zero_add]
           abel

noncomputable def supportMinimum (K : Type*) [Field K] [CharP K 2] [Algebra F K] [Fintype K]
    [DecidableEq K] (d k : ℕ) := sInf {n : ℕ | ∃ P : Fin k → K[X], (∀ i,(P i).support ⊆ exponents d) ∧
      (Green51TwistedGraphs.graphMisses (fun i => (P i).eval)).card = n}

theorem support_minimum (K : Type*) [Field K] [CharP K 2] [Algebra F K] [Fintype K]
    [DecidableEq K] (d k : ℕ) : supportMinimum K d k = leastPolynomialOmissions K d k := by
  simp only [supportMinimum,leastPolynomialOmissions,admissible_iff_support]

theorem support_limit (d r : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2]
    [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)] [∀ n,DecidableEq (K n)]
    (m : ℕ → ℕ) (grow : Tendsto m atTop atTop) (dim : ∀ n,Module.finrank F (K n) = m n)
    (odd : ∀ n,Odd (m n)) :
    Tendsto (fun n => (supportMinimum (K n) d (r+1):ℝ)/
      (((Fintype.card (K n):ℝ)-1)*(Fintype.card (K n):ℝ))) atTop (𝓝 ((1:ℝ)/2^(r+1))) := by
  simp only [support_minimum]
  exact graph_limit d r K m grow dim odd

end Green51ReducedTrace

#print axioms Green51ReducedTrace.admissible_iff_support
#print axioms Green51ReducedTrace.support_minimum
#print axioms Green51ReducedTrace.support_limit
