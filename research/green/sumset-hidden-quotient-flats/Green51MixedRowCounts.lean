import Green51TotalMixedIncidences
import Green51MixtureShortfall
import Green51HiddenPointTuples

/-! # The number of surviving flat carriers through the observed labels -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Finset Green53BasisHoles Green51FixedCodimensionFlats Green51FlatMultiplicityLaw Green51HiddenFlatSampling
open scoped Classical

noncomputable def hits {V : Type*} [Fintype V] [DecidableEq V] {h : ℕ} (F : Finset (Finset V)) (z : Fin h → V) :=
  F.filter fun S => ∀ i,z i∈S

theorem votes_as_carriers {V : Type*} [Fintype V] [DecidableEq V] {h : ℕ} (F : Finset (Finset V)) (z : Fin h → V) :
    (votes (fun s : ↥F => s.val) z).card=(hits F z).card := by
  let f (i : ↥F) := if ∀ j,z j∈i.val then 1 else (0:ℕ)
  calc
    _ = ∑ i : ↥F,f i := by
      rw [votes,witnesses,card_filter]
      apply sum_congr rfl
      intro i _
      by_cases b : ∀ j,z j∈i.val <;> simp [f,clean,Fintype.mem_piFinset,b]
    _ = ∑ S∈F,if ∀ j,z j∈S then 1 else 0 := F.sum_coe_sort (fun S : Finset V => if ∀ j,z j∈S then (1:ℕ) else 0)
    _ = _ := (card_filter ..).symm

theorem complete_at_row {d r k h : ℕ} (a : Fin k → Cube d) (z : Fin h → Cube d) :
    complete r (a,z)=((hits (survivors r (univ.image a)) z).card:ℝ) := by
  let F := flatFamily d r
  let f (S : Finset (Cube d)) : ℝ := if (a,z)∈rows k h S then 1 else 0
  have eq : F.filter (fun S => (a,z)∈rows k h S)=hits (survivors r (univ.image a)) z := by
    ext S
    have block : Disjoint (univ.image a) S ↔ ∀ j,a j∉S := by rw [←clean_support];simp [clean,Fintype.mem_piFinset]
    simp only [F,hits,survivors,mem_filter,row_membership,block]
    tauto
  calc
    _ = ∑ S∈F,f S := F.sum_coe_sort f
    _ = _ := by dsimp only [f];rw [←sum_filter,eq];simp

theorem survivors_half {n r : ℕ} {D : Finset (Cube (n+r))} (i : ↥(survivors r D)) : i.val.card=2^n := by
  obtain ⟨f,onto,y,eq⟩ := mem_family.mp (mem_filter.mp i.property).1
  rw [←eq,onto_size f onto,Nat.add_sub_cancel]

theorem row_sum {n r h : ℕ} (D : Finset (Cube (n+r))) :
    (∑ z : Fin h → Cube (n+r),((hits (survivors r D) z).card:ℝ)) =
    (tally r D:ℝ)*((2:ℝ)^n)^h := by
  have e := first_votes h (fun i : ↥(survivors r D) => i.val)
  simp_rw [votes_as_carriers,survivors_half] at e
  simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at e
  exact_mod_cast e

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.votes_as_carriers
#print axioms Green51HiddenQuotientExperiments.complete_at_row
#print axioms Green51HiddenQuotientExperiments.survivors_half
#print axioms Green51HiddenQuotientExperiments.row_sum
