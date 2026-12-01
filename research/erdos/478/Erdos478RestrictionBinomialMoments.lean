import Erdos478IndexRestrictionWeights
import Mathlib.Data.Finset.Union

/-! Count marked subfamilies of fully retained collision edges, first
by the retained indices and then by all indices forced by the marks. -/
namespace Erdos478.IndexRestrictions
open Finset
variable {α β R : Type*} [DecidableEq α] [CommSemiring R]

def surviving (E : Finset β) (ends : β → Finset α) (J : Finset α) :=
  E.filter fun e ↦ ends e⊆J

theorem subfamily_survives {A E : Finset β} {ends : β → Finset α} {J : Finset α} :
    A⊆surviving E ends J ↔ A⊆E ∧ A.biUnion ends⊆J := by
  constructor
  · intro h
    refine ⟨h.trans (filter_subset ..),?_⟩
    intro x hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (h he)).2 hx
  · rintro ⟨sub,all⟩ e he
    exact mem_filter.mpr ⟨sub he,fun _ hx ↦ all (mem_biUnion.mpr ⟨e,he,hx⟩)⟩

theorem restriction_transform (V : Finset α) (E : Finset β) (ends : β → Finset α)
    (inside : ∀ e∈E,ends e⊆V) (u v y : R) :
    ∑ J∈V.powerset,subsetWeight V J u v*(y+1)^(surviving E ends J).card=
      ∑ A∈E.powerset,y^A.card*(u^(A.biUnion ends).card*(u+v)^(V.card-(A.biUnion ends).card)) := by
  have expand (J : Finset α) : subsetWeight V J u v*(y+1)^(surviving E ends J).card=
      ∑ A∈(surviving E ends J).powerset,y^A.card*subsetWeight V J u v := by
    rw [mul_comm,←sum_pow_mul_eq_add_pow y 1,sum_mul]
    simp
  simp_rw [expand]
  rw [sum_comm' (t':=E.powerset) (s':=fun A ↦ supersetsIn V (A.biUnion ends)) (by
    intro J A
    simp only [mem_powerset,subfamily_survives,supersetsIn,mem_filter]
    tauto)]
  apply sum_congr rfl
  intro A hA
  rw [←mul_sum,supersets_weight]
  intro i hi
  obtain ⟨e,he,hi⟩ := mem_biUnion.mp hi
  exact inside e (mem_powerset.mp hA he) hi

#print axioms surviving
#print axioms subfamily_survives
#print axioms restriction_transform
end Erdos478.IndexRestrictions
