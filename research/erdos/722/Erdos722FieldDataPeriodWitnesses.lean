import Erdos722SubfieldInterpolationRanks

/-! Enumerate all embeddings of a finite prime-characteristic field into
a fixed target by conjugating one chosen inclusion. -/
namespace Erdos722.CircleInterpolation
open SublineEmbeddings
variable {U L : Type*} [Field U] [Field L] [Finite U] [Finite L]
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) U] [Algebra (ZMod p) L]

noncomputable def conjugateHom (h : U →+* L) (j : Fin (Module.finrank (ZMod p) U)) : U →+* L :=
  h.comp ((FiniteField.frobeniusAlgHom (ZMod p) U)^j.val).toRingHom

omit [Finite U] [Finite L] [Algebra (ZMod p) L] in
theorem conjugate_apply (h : U →+* L) (j : Fin (Module.finrank (ZMod p) U)) (x : U) :
    conjugateHom p h j x=(h x)^(p^j.val) := by
  change h (((FiniteField.frobeniusAlgHom (ZMod p) U)^j.val) x)=_
  simp only [AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate,ZMod.card,map_pow]

theorem bijective_conjugates (h : U →+* L) : Function.Bijective (conjugateHom p h) := by
  classical
  have inj : Function.Injective (conjugateHom p h) := by
    intro i j eq
    apply (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) U).1
    ext x
    exact h.injective (RingHom.congr_fun eq x)
  have fit : Module.finrank (ZMod p) U∣Module.finrank (ZMod p) L :=
    FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨primeAlgebraHoms p h⟩
  have : Finite (U →+* L) := Finite.of_injective (fun g : U →+* L ↦ (g : U → L)) DFunLike.coe_injective
  apply inj.bijective_of_nat_card_le
  rw [Nat.card_congr (primeAlgebraHoms (K:=U) (L:=L) p),FiniteField.natCard_algHom_of_finrank_dvd fit,Nat.card_fin]

end Erdos722.CircleInterpolation

#print axioms Erdos722.CircleInterpolation.conjugateHom
#print axioms Erdos722.CircleInterpolation.conjugate_apply
#print axioms Erdos722.CircleInterpolation.bijective_conjugates
