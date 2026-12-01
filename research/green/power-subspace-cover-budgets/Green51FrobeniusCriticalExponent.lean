import Green51PowerOrbitCoverRealization

/-! # the odd-degree graph budget equals one plus the power orbit's binary critical exponent -/

open scoped Pointwise

open Green51FibreBalance Green51QuarticGraphs Green51FrobeniusCubicOrbit
open scoped Classical

namespace Green51PowerSubspaceCovers

variable (K : Type*) [Field K] [CharP K 2] [Algebra F K] [Fintype K] [DecidableEq K]

def attainable (k e : ℕ) : Prop := ∃ r ≤ k,∃ u b z : Option (Fin r) → K,(∀ i,u i≠0) ∧ Covers u b z e

variable {K}

theorem exact_budget {m : ℕ} (dim : Module.finrank F K=m) (odd : Odd m) (k e : ℕ) :
    attainable K k (e+2) ↔ ∃ U : Submodule F K,Module.finrank F (K ⧸ U) ≤ k ∧
      ∀ h : K,h≠0 → h^degree e∉U := by
  constructor
  · rintro ⟨r,le,u,b,z,nu,cov⟩
    let A := reciprocalMap u b
    let B := rightMap u 0 0
    let U := cancellationSpace A B
    have budget := dimension_budget A B
    have qdim := Submodule.finrank_quotient_add_finrank U
    have cost := nonzero_vertical u none (nu none)
    change 0 < Module.finrank F B.range at cost
    have size : Module.finrank F (Option (Fin r) → F)=r+1 := by simp
    change Module.finrank F K+Module.finrank F B.range ≤ Module.finrank F U+_ at budget
    rw [size] at budget
    exact ⟨U,by omega,(cover_iff dim odd u b z nu e).mp cov⟩
  · rintro ⟨U,le,avoid⟩
    obtain ⟨b,cov⟩ := realize_avoiding dim odd e U avoid
    exact ⟨_,le,(fun _ => 1),b,0,fun _ => one_ne_zero,cov⟩

theorem original {m : ℕ} (dim : Module.finrank F K=m) (hm : 2 ≤ m) (odd : Odd m) (k e : ℕ) :
    attainable K k e ↔ ∃ U : Submodule F K,Module.finrank F (K ⧸ U) ≤ k ∧
      ∀ h : K,h≠0 → h^(2^(e+m)-3)∉U := by
  let j := e+m-2
  have eq : j+2=e+m := by dsimp [j];omega
  have card : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  have result := exact_budget dim odd k j
  unfold attainable Covers at result ⊢
  unfold degree at result
  simp_rw [eq,periodic m e card] at result
  exact result

end Green51PowerSubspaceCovers

#print axioms Green51PowerSubspaceCovers.exact_budget
#print axioms Green51PowerSubspaceCovers.original
