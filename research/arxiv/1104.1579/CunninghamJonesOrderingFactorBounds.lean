import CunninghamJonesResolventDegreeTest

/-! Ordering resolvents split even when specialization repeats some of the input roots. -/
namespace CunninghamChain.JonesJointFields
open Polynomial JonesOrdering
noncomputable section
variable {F : Type*} [Field F]

theorem enumerate_with_multiplicity (f : F[X]) (mon : f.Monic) (sp : f.Splits) {n : ℕ}
    (degree : f.natDegree=n) : ∃ a : Fin n → F, f=∏ i,(X-C (a i)) := by
  let l := f.roots.toList
  have size : l.length=n := (Multiset.length_toList _).trans (sp.natDegree_eq_card_roots.symm.trans degree)
  rw [←size]
  refine ⟨fun i => l[i.val],?_⟩
  rw [←List.prod_ofFn,List.ofFn_getElem_eq_map l (fun x => X-C x)]
  calc
    f = (f.roots.map (fun x => X-C x)).prod := sp.eq_prod_roots_of_monic mon
    _ = _ := by rw [←Multiset.coe_toList f.roots];rfl

theorem all_orderings_split {f : F[X]} (mon : f.Monic) {n : ℕ} (degree : f.natDegree=n) (M : ℕ) :
    ((resolvent n M f).map (algebraMap F f.SplittingField)).Splits := by
  obtain ⟨a,fac⟩ := enumerate_with_multiplicity _ (mon.map _) (SplittingField.splits f)
    ((mon.natDegree_map _).trans degree)
  rw [resolvent_fibre _ f a fac M]
  exact Splits.prod (fun _ _ => Splits.X_sub_C _)

theorem ordering_factor_degree_le {f h : F[X]} (mon : f.Monic) {n : ℕ} (degree : f.natDegree=n)
    {M : ℕ} (unit : (resolvent n M f).Monic) (ir : Irreducible h) (dv : h∣resolvent n M f) :
    h.natDegree≤Module.finrank F f.SplittingField := by
  have sp := (all_orderings_split mon degree M).of_dvd (Polynomial.map_ne_zero unit.ne_zero)
    ((map_dvd_map' _).mpr dv)
  exact Nat.le_of_dvd Module.finrank_pos (ir.natDegree_dvd_finrank sp)

#print axioms enumerate_with_multiplicity
#print axioms ordering_factor_degree_le
end
end CunninghamChain.JonesJointFields
