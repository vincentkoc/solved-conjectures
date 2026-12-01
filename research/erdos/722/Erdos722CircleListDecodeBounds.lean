import Erdos722SourceFrameMultiplicity

/-! For any received word on any punctured source set, the third
binomial agreement moment is exact. Repeated target labels are allowed. -/
namespace Erdos722.CircleInterpolation
open Finset Matrix OnePoint SublinePencils SublineEmbeddings
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

noncomputable def goodTriples (A : Finset (OnePoint K)) (w : OnePoint K → OnePoint L) :=
  (A.powersetCard 3).filter (fun X : Finset (OnePoint K) ↦ Set.InjOn w (X:Set (OnePoint K)))

theorem triple_mass (ep : E≠⊤) (ec : 2<Fintype.card E) (A : Finset (OnePoint K)) (w : OnePoint K → OnePoint L) :
    (∑ X∈A.powersetCard 3,((fullMaps E F).filter (fun u ↦ ∀ x∈X,u x=w x)).card)=
    (goodTriples A w).card*(if Nat.card E=Nat.card F then Nat.card (K →+* L) else 0) := by
  classical
  rw [sum_congr rfl fun X hx ↦ triple_readout_count E F ep ec X (mem_powersetCard.mp hx).2 w]
  by_cases eq : Nat.card E=Nat.card F
  · simp only [eq,true_and,if_true,goodTriples,sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,Nat.cast_id]
  · simp only [eq,false_and,if_false,sum_const_zero,mul_zero]

set_option maxHeartbeats 700000 in
theorem third_census (ep : E≠⊤) (ec : 2<Fintype.card E) (A : Finset (OnePoint K)) (w : OnePoint K → OnePoint L) :
    (∑ u∈fullMaps E F,(agreements A (u : OnePoint K → OnePoint L) w).card.choose 3)=
    (goodTriples A w).card*(if Nat.card E=Nat.card F then Nat.card (K →+* L) else 0) := by
  refine (agreement_moment (fullMaps E F) (fun u ↦ (u : OnePoint K → OnePoint L)) A w 3).trans (Eq.trans ?_ (triple_mass E F ep ec A w))
  apply sum_congr rfl
  intro X _
  apply congrArg card
  ext u
  simp only [mem_filter]

set_option maxHeartbeats 700000 in
theorem list_census (ep : E≠⊤) (ec : 2<Fintype.card E) (A : Finset (OnePoint K)) (w : OnePoint K → OnePoint L) (t : ℕ) :
    ((fullMaps E F).filter (fun u : OnePoint K ↪ OnePoint L ↦ t≤(agreements A (u : OnePoint K → OnePoint L) w).card)).card*t.choose 3≤
    (goodTriples A w).card*(if Nat.card E=Nat.card F then Nat.card (K →+* L) else 0) := by
  refine (agreement_list_bound (fullMaps E F) (fun u ↦ (u : OnePoint K → OnePoint L)) A w 3 t).trans_eq (Eq.trans ?_ (triple_mass E F ep ec A w))
  apply sum_congr rfl
  intro X _
  apply congrArg card
  ext u
  simp only [mem_filter]

end Erdos722.CircleInterpolation

#print axioms Erdos722.CircleInterpolation.goodTriples
#print axioms Erdos722.CircleInterpolation.triple_mass
#print axioms Erdos722.CircleInterpolation.third_census
#print axioms Erdos722.CircleInterpolation.list_census
