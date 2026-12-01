import CunninghamJonesEvenTraceNonvanishing
import CunninghamJonesEvenTraceFamily
import Mathlib.FieldTheory.PolynomialGaloisGroup

/-! Generic nonvanishing uses the geometric symmetric group of the Jones polynomial. -/
namespace CunninghamChain.JonesEvenTrace
open Polynomial Finset MulAction IntermediateField
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I]

theorem generic_obstruction {K : Type*} [Field K] [CharZero K] {f : K[X]} (mon : f.Monic)
    (sep : f.Separable) (degree : Fintype.card I=f.natDegree)
    (full : Function.Surjective (toPermHom f.Gal (f.rootSet f.SplittingField)))
    {s : Finset I} (nonempty : s.Nonempty) (proper : ∃ b, b∉s)
    (A : ℤ[X]) (pos : 0<A.natDegree) (small : A.natDegree<Fintype.card I) :
    obstruction A s f≠0 := by
  let L:=f.SplittingField
  let φ:=algebraMap K L
  let P:=f.map φ
  have split : P.Splits:=SplittingField.splits f
  have count : Fintype.card (f.rootSet L)=f.natDegree := card_rootSet_eq_natDegree sep split
  let e : I ≃ f.rootSet L:=Fintype.equivOfCardEq (degree.trans count.symm)
  let r : I ↪ L:=e.toEmbedding.trans (Function.Embedding.subtype _)
  have hu : univ.map r=P.roots.toFinset := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i,_,rfl⟩:=mem_map.mp hx
      exact (e i).property
    · intro hx
      refine mem_map.mpr ⟨e.symm ⟨x,hx⟩,mem_univ _,?_⟩
      change (e (e.symm ⟨x,hx⟩)).val=x
      simp
  have hr : P.roots=univ.val.map r := calc
    _ = P.roots.toFinset.val := (Multiset.dedup_eq_self.mpr (nodup_roots sep.map)).symm
    _ = (univ.map r).val := congrArg Finset.val hu.symm
    _ = _ := rfl
  have fac : P=rootPolynomial (r : I → L) := by
    rw [split.eq_prod_roots_of_monic (mon.map _),hr]
    simp only [rootPolynomial,Finset.prod,Multiset.map_map,Function.comp_def]
  have transports (π : Equiv.Perm I) : ∃ g : L ≃+* L, ∀ i, g (r i)=r (π i) := by
    obtain ⟨g,hg⟩:=full (e.permCongr π)
    refine ⟨g.toRingEquiv,fun i => ?_⟩
    have h:=congrArg Subtype.val (Equiv.congr_fun hg (e i))
    change g ((e i).val)=((e.permCongr π) (e i)).val at h
    change g ((e i).val)=(e (π i)).val
    simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply] using h
  intro zero
  have h:=congrArg φ zero
  rw [obstruction_map,map_zero] at h
  exact nonzero_at_symmetric_roots A r pos small transports nonempty proper (fac ▸ h)


#print axioms generic_obstruction
end
end CunninghamChain.JonesEvenTrace
