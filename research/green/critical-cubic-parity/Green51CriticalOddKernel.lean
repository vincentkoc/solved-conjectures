import Green51CubicAffineTraceFibre

/-! # a forced vertical kernel below the critical dimension -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51FrobeniusCubicOrbit
open Green51PowerSubspaceCovers Green51PowerOrbitOptima
open scoped Classical

namespace Green51CriticalCubicParity

variable {I K : Type*} [Fintype I] [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem vertical_kernel (L : K×K →ₗ[F] (I → F)) (room : Fintype.card I < 2*Module.finrank F K)
    (vertical : ∀ p,L p=0 → p.1=0) : ∃ y : K, y≠0 ∧ L (0,y)=0 := by
  by_contra! no
  have ker : L.ker=⊥ := by
    ext p
    change L p=0 ↔ p=0
    constructor
    · rintro zero
      obtain ⟨s,y⟩ := p
      obtain rfl : s=0 := vertical (s,y) zero
      by_cases eq : y=0
      · exact Prod.ext rfl eq
      · exact (no y eq zero).elim
    · rintro rfl;exact map_zero L
  have inj := LinearMap.ker_eq_bot.mp ker
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at dim
  omega

theorem odd_vertical {m : ℕ} (hm : 2 ≤ m) (dim : Module.finrank F K=m) (odd : Odd m)
    (u b z : I → K) (nu : ∀ i,u i≠0) (e : ℕ) (room : Fintype.card I < 2*m)
    (full : ∀ s : K,s≠0 ↔ s∈orbit K (2^(e+m)-3)) (cov : Covers u b z e) :
    ∃ y : K, y≠0 ∧ ∀ i,Algebra.trace F K (y/u i)=0 := by
  have card : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  have par : parityVector K I=0 := by
    funext i
    change Algebra.trace F K 1+1=0
    rw [Green51CubicOmissions.odd_trace dim odd,CharTwo.add_self_eq_zero]
  have v := (full_orbit hm card u b z nu e full).mp cov
  rw [par,neg_zero] at v
  obtain ⟨y,ny,eq⟩ := vertical_kernel (modelMap u b) (by rwa [dim]) v
  refine ⟨y,ny,fun i => ?_⟩
  simpa only [coordinate,mul_zero,zero_add,Pi.zero_apply] using congrFun eq i

end Green51CriticalCubicParity

#print axioms Green51CriticalCubicParity.vertical_kernel
#print axioms Green51CriticalCubicParity.odd_vertical
