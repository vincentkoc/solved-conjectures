import Green39PreterminalGrowth
import Green39TerminalQuotientCost

/-! # A finite bound on the first order attaining the optimal quotient cover -/

open Finset Green39FullCoverPeriods Green39ListExpansionMinimum Green39TerminalStationaryMinimum
open Green39PreterminalGrowth Green39TerminalQuotientCost
open scoped Classical Pointwise

namespace Green39FastTerminalCover

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

private theorem iterations {A T : Finset G} (tn : T.Nonempty) (cov : A+T=univ) (Ss : List (Finset G))
    {k δ : ℕ} (kp : 0<k) (gain : admissible (Fintype.card G) k δ) (sizes : ∀ S∈Ss,k≤S.card) :
    T.card+Ss.length*δ ≤ (T+Ss.sum).card ∨ stationary k (T+Ss.sum).card A := by
  induction Ss generalizing T with
  | nil => simp
  | cons S Ss ih =>
    have ks := sizes S (by simp)
    have sn := card_pos.mp (kp.trans_le ks)
    have rest : ∀ Q∈Ss,k≤Q.card := fun Q hs => sizes Q (by simp [hs])
    have ne : Ss.sum.Nonempty := Green39TestListGrowth.sum_nonempty Ss (fun Q hs => card_pos.mp (kp.trans_le (rest Q hs)))
    have cov' := full_of_nonempty A T cov S sn
    rw [List.sum_cons,←add_assoc,List.length_cons,Nat.succ_mul]
    obtain more|large := step T S tn sn ks gain
    · obtain tail|stop := ih (tn.add sn) cov' rest
      · exact Or.inl (by omega)
      · exact Or.inr stop
    · exact Or.inr ⟨T+S,cov',large,card_le_card_add_right (s:=T+S) ne⟩

theorem estimate {A : Finset G} {k r δ : ℕ} (kp : 0<k) (ne : A.Nonempty) (fit : k≤Fintype.card G)
    (gain : admissible (Fintype.card G) k δ) :
    min (terminal k A) (minimum k 0 A+r*δ) ≤ minimum k r A ∧ minimum k r A≤terminal k A := by
  refine ⟨?_,minimum_le ne fit⟩
  obtain ⟨T,Ss,cov,len,sizes,sz⟩ := Green39ListExpansionMinimum.witness (h:=r) ne fit
  have tn : T.Nonempty := by
    by_contra! empty
    have yes : (0:G)∈A+T := cov.symm ▸ mem_univ _
    simp [empty] at yes
  have base : minimum k 0 A ≤ T.card := le_of_feasible ⟨T,[],cov,rfl,by simp,by simp⟩
  obtain grow|stop := iterations tn cov Ss kp gain sizes
  · rw [len] at grow
    exact (min_le_right ..).trans ((Nat.add_le_add_right base _).trans (grow.trans sz))
  · exact (min_le_left ..).trans ((le_of_stationary stop).trans sz)

theorem half_rate {A : Finset G} {k r : ℕ} (kp : 0<k) (ne : A.Nonempty) (fit : k≤Fintype.card G)
    (enough : terminal k A-minimum k 0 A≤r*((k+1)/2)) : minimum k r A=terminal k A := by
  obtain ⟨lo,hi⟩ := estimate (r:=r) kp ne fit (half_admissible _ _)
  rw [min_eq_left (by omega)] at lo
  exact le_antisymm hi lo

#print axioms estimate
#print axioms half_rate

end Green39FastTerminalCover
