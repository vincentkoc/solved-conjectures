import CunninghamJonesOrderingFibres
import CunninghamJonesPrimitiveRootOrdering

/-! An ordering resolvent of degree n! tests whether the geometric group is symmetric. -/
namespace CunninghamChain.JonesOrdering
open Polynomial Finset Erdos478.EffectiveResolvent
noncomputable section
variable {F : Type*} [Field F] {n : ℕ}

theorem ordering_shape (f : F[X]) (a : Fin n → f.SplittingField)
    (fac : f.map (algebraMap F f.SplittingField)=∏ i,(X-C (a i))) (M : ℕ) :
    (resolvent n M f).Monic ∧ (resolvent n M f).natDegree=n.factorial ∧
      (resolvent n M f).aeval (tag a (Equiv.refl _) (M:f.SplittingField))=0 := by
  classical
  let j := algebraMap F f.SplittingField
  have eq := resolvent_fibre j f a fac M
  constructor
  · apply ((j.injective).monic_map_iff).mpr
    rw [eq]
    exact monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  constructor
  · rw [←natDegree_map (f:=j),eq,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [Fintype.card_perm]
  · change (resolvent n M f).eval₂ j _=0
    rw [←eval_map,eq]
    simp only [eval_prod,eval_sub,eval_X,eval_C,Finset.prod_eq_zero_iff]
    exact ⟨Equiv.refl _,mem_univ _,sub_self _⟩

theorem ordering_separable_iff (f : F[X]) (a : Fin n → f.SplittingField)
    (fac : f.map (algebraMap F f.SplittingField)=∏ i,(X-C (a i))) (M : ℕ) :
    (resolvent n M f).Separable ↔ Function.Injective (fun σ => tag a σ (M:f.SplittingField)) := by
  rw [←separable_map (algebraMap F f.SplittingField),resolvent_fibre _ f a fac M]
  exact separable_prod_X_sub_C_iff

theorem resolvent_irreducible_iff {f : F[X]} (sep : f.Separable) {a : Fin n ↪ f.SplittingField}
    (fac : f.map (algebraMap F f.SplittingField)=∏ i,(X-C (a i))) (M : ℕ)
    (hs : (resolvent n M f).Separable) :
    Irreducible (resolvent n M f) ↔ Module.finrank F f.SplittingField=n.factorial := by
  have inj := (ordering_separable_iff f a fac M).mp hs
  have deg := ordering_minpoly_degree sep a fac M inj
  obtain ⟨mon,dr,root⟩ := ordering_shape f a fac M
  have hi := IsIntegral.of_finite F (tag a (Equiv.refl _) (M:f.SplittingField))
  constructor
  · intro irr
    rw [←deg,←minpoly.eq_of_irreducible_of_monic irr root mon,dr]
  · intro rank
    have eq := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) mon (minpoly.dvd _ _ root)
      (dr.trans (rank.symm.trans deg.symm)).le
    rw [eq]
    exact minpoly.irreducible hi

theorem resolvent_test {f : F[X]} (hm : f.Monic) (sep : f.Separable) (degree : f.natDegree=n)
    (M : ℕ) (hs : (resolvent n M f).Separable) :
    Irreducible (resolvent n M f) ↔ Module.finrank F f.SplittingField=n.factorial := by
  obtain ⟨a,ha⟩ := enumerate_roots _ (hm.map _) (SplittingField.splits f) sep.map
    ((hm.natDegree_map _).trans degree)
  exact resolvent_irreducible_iff sep ha M hs

theorem exists_separable_ordering [CharZero F] {f : F[X]} (hm : f.Monic) (sep : f.Separable)
    (degree : f.natDegree=n) (hn : 0<n) :
    ∃ M≤n*(n.factorial)^2, (resolvent n M f).Separable ∧ (resolvent n M f).Monic ∧
      (resolvent n M f).natDegree=n.factorial := by
  obtain ⟨a,ha⟩ := enumerate_roots _ (hm.map _) (SplittingField.splits f) sep.map
    ((hm.natDegree_map _).trans degree)
  obtain ⟨M,bound,inj⟩ := exists_separator hn a
  exact ⟨M,by simpa [Fintype.card_perm] using bound,(ordering_separable_iff f a ha M).mpr inj,
    (ordering_shape f a ha M).1,(ordering_shape f a ha M).2.1⟩

#print axioms resolvent_test
#print axioms exists_separable_ordering
end
end CunninghamChain.JonesOrdering
