import ArtinFinitePrimeProducts
import ArtinShiftedPrimeFactorTail
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! The finite local main terms converge to the pinned Artin constant. -/

set_option pp.fullNames true

open Finset Filter
open scoped Topology
namespace ArtinPrimitiveRootsConjecture.TranslatedVariance

theorem finite_product_limit :
    Tendsto (fun K : ℕ => finiteProduct K.primesLE) atTop (𝓝 ArtinConstant) := by
  classical
  let v (q : ℕ) : ℝ := 1/((q:ℝ)*(q-1))
  have vp {q : ℕ} (hq : 1 ≤ q) : 0 ≤ v q := by
    have : (1:ℝ) ≤ q := by exact_mod_cast hq
    dsimp [v];positivity
  have small : Summable (fun q : Nat.Primes => v q.val) := by
    apply summable_of_sum_le (c:=1) (fun q => vp q.prop.one_le)
    intro T
    let D := T.sup (fun q => q.val)
    have sub : T.image Subtype.val ⊆ Ioc 1 D := by
      intro n h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact mem_Ioc.mpr ⟨q.prop.one_lt,le_sup hq⟩
    calc
      _ = ∑ q ∈ T.image Subtype.val, v q := (sum_image Subtype.val_injective.injOn).symm
      _ ≤ ∑ q ∈ Ioc 1 D, v q := sum_le_sum_of_subset_of_nonneg sub (fun q h _ => vp (mem_Ioc.mp h).1.le)
      _ ≤ 1 := by simpa [v] using reciprocal_tail 1 D (by decide)
  have mult := Real.multipliable_one_add_of_summable small.neg
  let cut (K : ℕ) : Finset Nat.Primes := K.primesLE.subtype Nat.Prime
  have mem (K : ℕ) (q : Nat.Primes) : q ∈ cut K ↔ q.val ≤ K := by
    exact (Finset.mem_subtype (p:=Nat.Prime) (s:=K.primesLE) (a:=q)).trans
      (Nat.mem_primesLE.trans (and_iff_left q.prop))
  have mono : Monotone cut := fun K L h q hq => (mem L q).mpr (((mem K q).mp hq).trans h)
  have tends := mono.tendsto_atTop_finset (fun q => ⟨q.val,(mem q.val q).mpr le_rfl⟩)
  have lim := mult.hasProd.comp tends
  change Tendsto (fun K => ∏ q ∈ cut K, (1 + -(v q.val))) atTop _ at lim
  have calcprod (K : ℕ) : (∏ q ∈ cut K, (1 + -(v q.val))) = finiteProduct K.primesLE :=
    prod_subtype_of_mem (s:=K.primesLE) (fun q => 1 + -v q) (fun q => Nat.prime_of_mem_primesLE)
  have same := lim.congr' (Eventually.of_forall calcprod)
  simpa only [ArtinConstant,v,sub_eq_add_neg,Pi.neg_apply] using same

#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.finite_product_limit

end ArtinPrimitiveRootsConjecture.TranslatedVariance
