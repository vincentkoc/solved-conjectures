import Erdos478AffineRootRelation
import Erdos478ResolventFrobenius
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! Degree separation makes the integer obstruction nonzero for every pair
of coefficients whose sum is nonzero. -/
namespace Erdos478.ProgressionErasures
open Polynomial Finset EffectiveResolvent
noncomputable section

private theorem scale_factors {K I : Type*} [Field K] [Fintype I] (x : I → K) (s : K) :
    (∏ i,(X-C (x i))).scaleRoots s=∏ i,(X-C (s*x i)) := by
  classical
  induction (univ : Finset I) using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | @insert i S hi ih => rw [prod_insert hi,prod_insert hi,mul_scaleRoots_of_noZeroDivisors,
      X_sub_C_scaleRoots,ih,mul_comm (x i) s]

theorem pair_degree {K : Type*} [Field K] (f g : K[X]) {d e : ℕ}
    (hf : f.IsMonicOfDegree d) (hg : g.IsMonicOfDegree e) (sf : f.Separable) (sg : g.Separable)
    (a b : K) : (pairPoly f g d e a b).IsMonicOfDegree (e*d) := by
  let L := AlgebraicClosure K
  let φ := algebraMap K L
  obtain ⟨x,hx⟩ := enumerate_roots (f.map φ) (hf.monic.map _) (IsAlgClosed.splits _)
    (sf.map (f:=φ)) ((hf.monic.natDegree_map _).trans hf.natDegree_eq)
  obtain ⟨y,hy⟩ := enumerate_roots (g.map φ) (hg.monic.map _) (IsAlgClosed.splits _)
    (sg.map (f:=φ)) ((hg.monic.natDegree_map _).trans hg.natDegree_eq)
  have factor : (pairPoly f g d e a b).map φ =
      ∏ i,∏ j,(X-C (φ b*y j+φ a*x i)) := by
    rw [pair_map _ _ _ hg.monic,hx,hy,pairPoly,scale_factors]
    simpa only [Fintype.card_fin] using weightedSum_factors (fun j => φ b*y j) (fun i => x i) (φ a)
  have mon (i : Fin d) : (∏ j,(X-C (φ b*y j+φ a*x i))).Monic :=
    monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  refine ⟨?_,(Function.Injective.monic_map_iff φ.injective).mpr
    (factor ▸ monic_prod_of_monic _ _ (fun i _ => mon i))⟩
  rw [←natDegree_map_eq_of_injective φ.injective,factor,natDegree_prod_of_monic _ _ (fun i _ => mon i)]
  have row (i : Fin d) : (∏ j,(X-C (φ b*y j+φ a*x i))).natDegree=e := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one]
  simp only [row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]

theorem relation_ne {K : Type*} [Field K] (f g h : K[X]) {d e k : ℕ}
    (hf : f.IsMonicOfDegree d) (hg : g.IsMonicOfDegree e) (hh : h.natDegree=k)
    (sf : f.Separable) (sg : g.Separable) (irr : Irreducible h) (gap : e*d<k)
    (a b : K) (nz : a+b≠0) : relation f g h d e k a b≠0 := by
  let P := pairPoly f g d e a b
  let q := P.comp (C (a+b)*X)
  have deg := pair_degree f g hf hg sf sg a b
  have nonzero : q≠0 := fun hz => deg.monic.ne_zero
    ((comp_C_mul_X_eq_zero_iff (p:=P) (mem_nonZeroDivisors_of_ne_zero nz)).mp hz)
  have dq : q.natDegree=e*d := by
    rw [show q=P.comp (C (a+b)*X) from rfl,natDegree_comp,natDegree_C_mul_X _ nz,Nat.mul_one]
    exact deg.natDegree_eq
  have cop := irr.coprime_iff_not_dvd.mpr (show ¬h∣q from fun hv =>
    (show q.natDegree<h.natDegree by omega).not_ge (natDegree_le_of_dvd hv nonzero))
  change resultant h q k (e*d)≠0
  simpa only [hh,dq] using resultant_ne_zero h q cop

#print axioms pair_degree
#print axioms relation_ne
end
end Erdos478.ProgressionErasures
