import Erdos478AffineRootRelation
import Mathlib.Data.Multiset.Fintype
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! Degrees and roots of the polynomial for a weighted sum of two algebraic
coordinates. The inputs may have multiple roots, as happens after adding
earlier coordinates or setting a weight to zero. -/
namespace Erdos478.AffineEndpointSets
open Finset Polynomial EffectiveResolvent ProgressionErasures
open scoped Classical
noncomputable section

private theorem split_product {L : Type*} [Field L] (P : L[X]) (hm : P.Monic) (hs : P.Splits) :
    P=∏ x : P.roots,(X-C (x:L)) := by
  classical
  exact (hs.eq_prod_roots_of_monic hm).trans
    (congrArg Multiset.prod (Multiset.map_univ P.roots (fun x : L => X-C x)).symm)

theorem sum_degree {K : Type*} [Field K] (f g : K[X]) {d e : ℕ}
    (hf : f.IsMonicOfDegree d) (hg : g.IsMonicOfDegree e) (a : K) :
    (weightedSum f g a d e).IsMonicOfDegree (e*d) := by
  classical
  let L := AlgebraicClosure K
  let φ := algebraMap K L
  let F := f.map φ
  let G := g.map φ
  have cf : Fintype.card F.roots=d := by
    rw [Multiset.card_coe,←(IsAlgClosed.splits F).natDegree_eq_card_roots]
    exact (hf.monic.natDegree_map _).trans hf.natDegree_eq
  have cg : Fintype.card G.roots=e := by
    rw [Multiset.card_coe,←(IsAlgClosed.splits G).natDegree_eq_card_roots]
    exact (hg.monic.natDegree_map _).trans hg.natDegree_eq
  let row (y : G.roots) := ∏ x : F.roots,(X-C ((x:L)+φ a*(y:L)))
  have factor : (weightedSum f g a d e).map φ=∏ y,row y := by
    rw [map_weightedSum]
    have H := weightedSum_factors (fun x : F.roots => (x:L)) (fun y : G.roots => (y:L)) (φ a)
    rw [←split_product F (hf.monic.map _) (IsAlgClosed.splits _),
      ←split_product G (hg.monic.map _) (IsAlgClosed.splits _),cf,cg] at H
    exact H
  have mon (y : G.roots) : (row y).Monic :=
    monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have sz (y : G.roots) : (row y).natDegree=d := by
    rw [show row y=∏ x : F.roots,(X-C ((x:L)+φ a*(y:L))) from rfl,
      natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one,cf]
  refine ⟨?_,(Function.Injective.monic_map_iff φ.injective).mpr
    (factor ▸ monic_prod_of_monic _ _ (fun y _ => mon y))⟩
  rw [←natDegree_map_eq_of_injective φ.injective,factor,natDegree_prod_of_monic _ _ (fun y _ => mon y)]
  simp [sz,cg]

theorem sum_root {K : Type*} [Field K] (f g : K[X]) {d e : ℕ}
    (hf : f.IsMonicOfDegree d) (hg : g.IsMonicOfDegree e) (he : 0<e) (a : K)
    {x y : K} (hx : f.IsRoot x) (hy : g.IsRoot y) :
    (weightedSum f g a d e).IsRoot (x+a*y) := by
  simpa only [pairPoly,scaleRoots_one,one_mul,add_comm (a*y) x] using
    pair_root hg.natDegree_eq.le hf.natDegree_eq.le he a 1 hy hx

#print axioms sum_degree
#print axioms sum_root
end
end Erdos478.AffineEndpointSets
