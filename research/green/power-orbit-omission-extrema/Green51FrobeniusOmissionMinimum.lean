import Green51OneLeadingCoefficientDominance
import Green51OrbitSectionMinimum
import Green51CubicVerticalRank

/-! # the sharp common omission count and rigidity before a complete cover -/

open scoped Pointwise

open Green51FibreBalance Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerSubspaceCovers
open scoped Classical

namespace Green51PowerOrbitOptima

variable (K : Type*) [Field K] [CharP K 2] [Algebra F K] [Fintype K] [DecidableEq K]

def counts (k e : ℕ) : Set ℕ := {n | ∃ u b z : Option (Fin k) → K,(∀ i,u i≠0) ∧ missing u b z e=n}

variable {K}

theorem minimum {m : ℕ} (dim : Module.finrank F K=m) (odd : Odd m) (k e : ℕ) :
    IsLeast (counts K k (e+2)) (bestRows (fun h : K => h^degree e) k*2^(m-1)) := by
  let P : K → K := (·^degree e)
  obtain ⟨U,cap,count⟩ := best_attained P k
  obtain ⟨C,ker⟩ := exact_code k U cap
  constructor
  · refine ⟨(fun _ => 1),anchored C,0,fun _ => one_ne_zero,?_⟩
    rw [exact_anchor dim odd C e,ker]
    exact congrArg (·*2^(m-1)) count
  · rintro n ⟨u,b,z,nu,hn⟩
    obtain ⟨V,cod,weak,_⟩ := dominate dim odd u b z nu e
    have capV : Module.finrank F (K ⧸ V) ≤ k := by simpa using cod
    exact (Nat.mul_le_mul_right _ (best_le P k V capV)).trans (weak.trans_eq hn)

theorem anchored_optimum {m : ℕ} (dim : Module.finrank F K=m) (odd : Odd m) (k e : ℕ) :
    ∃ b : Option (Fin k) → K,IsLeast (counts K k (e+2)) (missing (fun _ => 1) b 0 (e+2)) := by
  obtain ⟨U,cap,count⟩ := best_attained (fun h : K => h^degree e) k
  obtain ⟨C,ker⟩ := exact_code k U cap
  refine ⟨anchored C,?_⟩
  rw [exact_anchor dim odd C e,ker,count]
  exact minimum dim odd k e

theorem necessary_leading {m k : ℕ} (dim : Module.finrank F K=m) (odd : Odd m)
    (u b z : Option (Fin k) → K) (nu : ∀ i,u i≠0) (e : ℕ) (positive : 0 < missing u b z (e+2))
    (opt : IsLeast (counts K k (e+2)) (missing u b z (e+2))) (i j : Option (Fin k)) : u i=u j := by
  apply Green51CubicRigidity.common_leading u 0 0 nu _ i j
  change Module.finrank F (rightMap u 0 0).range ≤ 1
  by_contra! large
  obtain ⟨V,cod,_,better⟩ := dominate dim odd u b z nu e
  have cap : Module.finrank F (K ⧸ V) ≤ k := by simpa using cod
  obtain ⟨C,ker⟩ := exact_code k V cap
  have rival : missing (fun _ => 1) (anchored C) 0 (e+2)∈counts K k (e+2) :=
    ⟨_,_,_,fun _ => one_ne_zero,rfl⟩
  have low := opt.2 rival
  rw [exact_anchor dim odd C e,ker] at low
  exact (Nat.not_lt_of_ge low) (better large positive)

end Green51PowerOrbitOptima

#print axioms Green51PowerOrbitOptima.minimum
#print axioms Green51PowerOrbitOptima.anchored_optimum
#print axioms Green51PowerOrbitOptima.necessary_leading
