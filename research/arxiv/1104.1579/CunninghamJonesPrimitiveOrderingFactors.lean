import CunninghamJonesResolventDegreeTest

/-! Every tag of a separating ordering resolvent generates the entire splitting field. -/
namespace CunninghamChain.JonesJointFields
open Polynomial JonesOrdering Finset Erdos478.EffectiveResolvent
open scoped Classical
noncomputable section
variable {F : Type*} [Field F]

theorem minpoly_of_any_ordering {f : F[X]} {n : ℕ} (sep : f.Separable)
    (a : Fin n ↪ f.SplittingField) (fac : f.map (algebraMap F f.SplittingField)=∏ i,(X-C (a i)))
    (M : ℕ) (rs : (resolvent n M f).Separable) (σ : Equiv.Perm (Fin n)) :
    (minpoly F (tag a σ (M:f.SplittingField))).natDegree=Module.finrank F f.SplittingField := by
  let b := σ.toEmbedding.trans a
  have fac' : f.map (algebraMap F f.SplittingField)=∏ i,(X-C (b i)) :=
    fac.trans (Equiv.prod_comp σ (fun i => X-C (a i))).symm
  have inj := (ordering_separable_iff f b fac' M).mp rs
  have equal : tag b (Equiv.refl _) (M:f.SplittingField)=tag a σ (M:f.SplittingField) := by
    simp only [tag_sum];rfl
  rw [←equal]
  exact ordering_minpoly_degree sep b fac' M inj

theorem primitive_resolvent_factor {f H : F[X]} {n : ℕ} (mon : f.Monic) (sep : f.Separable)
    (degree : f.natDegree=n) {M : ℕ} (rs : (resolvent n M f).Separable) (mh : H.Monic)
    (pos : 0<H.natDegree) (dvd : H∣resolvent n M f) (le : H.natDegree≤Module.finrank F f.SplittingField) :
    Irreducible H ∧ H.natDegree=Module.finrank F f.SplittingField := by
  let E := f.SplittingField
  let j := algebraMap F E
  obtain ⟨a,fac⟩ := enumerate_roots _ (mon.map _) (SplittingField.splits f) sep.map
    ((mon.natDegree_map _).trans degree)
  have eq := resolvent_fibre j f a fac M
  have whole : ((resolvent n M f).map j).Splits := eq ▸ Splits.prod (fun _ _ => Splits.X_sub_C _)
  have shape := ordering_shape f a fac M
  have dv := (map_dvd_map' j).mpr dvd
  have small := whole.of_dvd (Polynomial.map_ne_zero shape.1.ne_zero) dv
  obtain ⟨z,hz⟩ := small.exists_eval_eq_zero (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rwa [mh.natDegree_map])))
  have root : ((resolvent n M f).map j).IsRoot z := IsRoot.dvd hz dv
  rw [eq] at root
  obtain ⟨σ,_, tagEq⟩ := Finset.prod_eq_zero_iff.mp (show ∏ σ : Equiv.Perm (Fin n),(z-tag a σ (M:E))=0 by
    simpa only [IsRoot,eval_prod,eval_sub,eval_X,eval_C] using root)
  have dw := minpoly_of_any_ordering sep a fac M rs σ
  rw [←sub_eq_zero.mp tagEq] at dw
  have hit : H.aeval z=0 := by rwa [←eval_map_algebraMap]
  have mu := minpoly.monic (IsIntegral.of_finite F z)
  have equ := eq_of_monic_of_dvd_of_natDegree_le mu mh (minpoly.dvd _ _ hit) (le.trans dw.symm.le)
  exact ⟨equ ▸ minpoly.irreducible (IsIntegral.of_finite F z),equ ▸ dw⟩

#print axioms minpoly_of_any_ordering
#print axioms primitive_resolvent_factor
end
end CunninghamChain.JonesJointFields
