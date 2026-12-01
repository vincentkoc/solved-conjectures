import Green51PowerOrbitGcdThreshold
import Green51CubicSubfieldCoverSaving

/-! # the odd-degree threshold and a fixed-exponent separation on infinitely many fields -/

open scoped Pointwise

open Green51FibreBalance Green51FrobeniusCubicOrbit

namespace Green51PowerSubspaceCovers

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [DecidableEq K]

theorem all_exponents {m : ℕ} (dim : Module.finrank F K=m) (hm : 2 ≤ m) (odd : Odd m) (e : ℕ) :
    attainable K m e ∧ (attainable K (m-1) e ↔ ¬ (2^(e+m)-3).Coprime (2^m-1)) := by
  have card : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  constructor
  · apply (original dim hm odd m e).mpr
    refine ⟨⊥,?_,fun h nh => ?_⟩
    · have rank := Submodule.finrank_quotient_add_finrank (⊥ : Submodule F K)
      simpa [dim] using rank.le
    · simpa using pow_ne_zero (2^(e+m)-3) nh
  · let j := e+m-2
    have eq : j+2=e+m := by dsimp [j];omega
    have check := shave_iff dim (by omega) odd j
    unfold attainable Covers degree at check
    simp_rw [eq,periodic m e card] at check
    rwa [card] at check

theorem subfield_contrast (j : ℕ) (dim : Module.finrank F K=117*(6*j+1)) :
    attainable K (78*(6*j+1)) 15 ∧ (∀ k,attainable K k 2 ↔ 117*(6*j+1) ≤ k) := by
  refine ⟨subfield_saving j dim,?_⟩
  intro k
  exact fourth_power dim ⟨351*j+58,by omega⟩ k

end Green51PowerSubspaceCovers

#print axioms Green51PowerSubspaceCovers.all_exponents
#print axioms Green51PowerSubspaceCovers.subfield_contrast
