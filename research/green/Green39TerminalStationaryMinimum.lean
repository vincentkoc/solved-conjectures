import Green39FullCoverPeriods

/-! # When a long sum of independently chosen tests first acquires a large period group -/

open Finset Green39FullCoverPeriods Green39ListExpansionMinimum Green39ManySetCoverCatalogue
open scoped Classical Pointwise

namespace Green39TerminalStationaryMinimum

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

def stationary (k n : ℕ) (A : Finset G) : Prop :=
  ∃ B : Finset G,A+B=univ ∧ k≤Nat.card (periods B) ∧ B.card≤n

noncomputable def terminal (k : ℕ) (A : Finset G) : ℕ :=
  if ex : ∃ n,stationary k n A then Nat.find ex else Fintype.card G

theorem le_of_stationary {A : Finset G} {k n : ℕ} (w : stationary k n A) : terminal k A≤n := by
  have ex : ∃ m,stationary k m A := ⟨n,w⟩
  simpa only [terminal,dif_pos ex] using Nat.find_min' ex w

theorem full_of_nonempty (A B : Finset G) (cov : A+B=univ) (S : Finset G) (ne : S.Nonempty) :
    A+(B+S)=univ := by
  rw [←add_assoc,cov]
  obtain ⟨s,hs⟩ := ne
  exact eq_univ_of_forall fun x => mem_add.mpr ⟨x-s,mem_univ _,s,hs,sub_add_cancel x s⟩

private theorem all_periods : periods (univ : Finset G)=⊤ := by
  apply top_unique
  intro x _
  apply (mem_periods ..).mpr
  exact eq_univ_of_forall fun y => mem_add.mpr ⟨x,mem_singleton_self _,y-x,mem_univ _,by abel⟩

theorem witness {A : Finset G} {k : ℕ} (ne : A.Nonempty) (fit : k≤Fintype.card G) :
    stationary k (terminal k A) A := by
  have ex : ∃ m,stationary k m A := by
    obtain ⟨a,ha⟩ := ne
    refine ⟨Fintype.card G,univ,eq_univ_of_forall (fun x => mem_add.mpr ⟨a,ha,x-a,mem_univ _,by abel⟩),?_,card_le_univ _⟩
    rw [all_periods]
    simpa [Nat.card_eq_fintype_card] using fit
  simpa only [terminal,dif_pos ex] using Nat.find_spec ex

theorem minimum_le {A : Finset G} {k r : ℕ} (ne : A.Nonempty) (fit : k≤Fintype.card G) :
    minimum k r A ≤ terminal k A := by
  obtain ⟨B,cov,large,cap⟩ := witness ne fit
  let U := (periods B : Set G).toFinset
  have sz : k≤U.card := by simpa [U,Nat.card_eq_fintype_card] using large
  have full := fixed_upper (r:=r) cov sz
  change minimum k r A ≤ (B+r • (periods B : Set G).toFinset).card at full
  rw [repeat_periods] at full
  exact full.trans cap

theorem grow_or_stop {A T : Finset G} (cover : A+T=univ) (Ss : List (Finset G)) {k : ℕ}
    (kp : 0<k) (sizes : ∀ S∈Ss,k≤S.card) :
    T.card+Ss.length ≤ (T+Ss.sum).card ∨ stationary k (T+Ss.sum).card A := by
  induction Ss generalizing T with
  | nil => simp
  | cons S Ss ih =>
    have ks := sizes S (by simp)
    have sn := card_pos.mp (kp.trans_le ks)
    have rest : ∀ Q∈Ss,k≤Q.card := fun Q hs => sizes Q (by simp [hs])
    have ne : Ss.sum.Nonempty := Green39TestListGrowth.sum_nonempty Ss (fun Q hs => card_pos.mp (kp.trans_le (rest Q hs)))
    have step := card_le_card_add_right (s:=T) sn
    rw [List.sum_cons,←add_assoc,List.length_cons]
    by_cases eq : (T+S).card=T.card
    · exact Or.inr ⟨T,cover,ks.trans (no_growth T S sn eq),step.trans (card_le_card_add_right (s:=T+S) ne)⟩
    · obtain high|stop := ih (full_of_nonempty A T cover S sn) rest
      · exact Or.inl (by omega)
      · exact Or.inr stop

theorem bounds {A : Finset G} {k r : ℕ} (kp : 0<k) (ne : A.Nonempty) (fit : k≤Fintype.card G) :
    min (terminal k A) (minimum k 0 A+r) ≤ minimum k r A ∧ minimum k r A≤terminal k A := by
  refine ⟨?_,minimum_le ne fit⟩
  obtain ⟨T,Ss,cover,len,sizes,sz⟩ := Green39ListExpansionMinimum.witness (h:=r) ne fit
  have base : minimum k 0 A ≤ T.card := le_of_feasible ⟨T,[],cover,rfl,by simp,by simp⟩
  obtain grow|stop := grow_or_stop cover Ss kp sizes
  · rw [len] at grow
    exact (min_le_right ..).trans ((Nat.add_le_add_right base _).trans (grow.trans sz))
  · exact (min_le_left ..).trans ((le_of_stationary stop).trans sz)

theorem stabilized {A : Finset G} {k r : ℕ} (kp : 0<k) (ne : A.Nonempty) (fit : k≤Fintype.card G)
    (enough : terminal k A-minimum k 0 A≤r) : minimum k r A=terminal k A := by
  obtain ⟨lo,hi⟩ := bounds (r:=r) kp ne fit
  rw [min_eq_left (by omega)] at lo
  exact le_antisymm hi lo

#print axioms full_of_nonempty
#print axioms witness
#print axioms minimum_le
#print axioms grow_or_stop
#print axioms bounds
#print axioms stabilized

end Green39TerminalStationaryMinimum
