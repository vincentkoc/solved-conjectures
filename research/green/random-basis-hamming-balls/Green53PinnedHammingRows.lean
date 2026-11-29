import Green53SampledAgreementCounts
import Green53SparseCoordinateUniformity

/-! # Agreement tails inside a fixed coordinate fibre -/

open scoped Pointwise

open Finset
namespace Green53BasisHoles

local notation "F" => ZMod 2
variable {n : ℕ} {J : Type*} [DecidableEq J]

def agreeing_bits (a : J → Cube n →ₗ[F] F) (N : Finset J) (c : J → F) (x : Cube n) :=
  N.filter fun j => a j x=c j

theorem extended_sample (a : J → Cube n →ₗ[F] F) (P T N : Finset J)
    (dis : Disjoint P T) (sub : T ⊆ N) (u c : J → F) :
    ((cylinder a P u).filter fun x => T ⊆ agreeing_bits a N c x) =
      cylinder a (P ∪ T) (fun j => if j ∈ P then u j else c j) := by
  classical
  ext x
  simp only [mem_filter,cylinder,mem_univ,true_and]
  constructor
  · rintro ⟨first,extra⟩ j hj
    split_ifs with h
    · exact first j h
    · exact (mem_filter.mp (extra ((mem_union.mp hj).resolve_left h))).2
  · intro h
    constructor
    · intro j hj
      simpa [hj] using h j (mem_union_left T hj)
    · intro j hj
      have hp : j ∉ P := fun hp => Finset.disjoint_left.mp dis hp hj
      exact mem_filter.mpr ⟨sub hj,by simpa [hp] using h j (mem_union_right P hj)⟩

theorem conditional_sample (a : J → Cube n →ₗ[F] F) (P N : Finset J)
    (dis : Disjoint P N) (u c : J → F) (t : ℕ)
    (indep : independent_readings a (P.card+t)) (T : Finset J) (hT : T ∈ N.powersetCard t) :
    ((cylinder a P u).filter fun x => T ⊆ agreeing_bits a N c x).card * 2^t = (cylinder a P u).card := by
  classical
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hT
  have apart := dis.mono_right sub
  have total : (P ∪ T).card = P.card+t := by rw [card_union_of_disjoint apart,size]
  have onto := indep (P ∪ T) total.le
  have rank := rank_budget a (P ∪ T) onto
  rw [extended_sample a P T N apart sub,cylinder_count _ _ onto,total,
    cylinder_count _ _ (indep P (by omega)),←pow_add]
  congr 1
  omega

theorem pinned_row (a : J → Cube n →ₗ[F] F) (P N : Finset J)
    (dis : Disjoint P N) (u c : J → F) (s t : ℕ) (indep : independent_readings a (P.card+t)) :
    ((cylinder a P u).filter fun x => s ≤ (agreeing_bits a N c x).card).card * s.choose t * 2^t ≤
      (cylinder a P u).card * N.card.choose t :=
  agreement_count _ N _ (fun _ _ => filter_subset _ _) s t
    (fun T hT => (conditional_sample a P N dis u c t indep T hT).le)

end Green53BasisHoles

#print axioms Green53BasisHoles.agreeing_bits
#print axioms Green53BasisHoles.extended_sample
#print axioms Green53BasisHoles.conditional_sample
#print axioms Green53BasisHoles.pinned_row
