import Green39OneEndedCyclicSet

/-! # Minima over covering progressions and over all thickened complements -/

open Finset Green39ProgressionErosion Green39PrimeFewEnds
open scoped Pointwise Classical

namespace Green39ProgressionMinima

variable {p : ℕ} [Fact p.Prime]

def covers (A : Finset (ZMod p)) (m : ℕ) : Prop :=
  ∃ d : ZMod p,d≠0 ∧ A+interval d m=univ

def attains (A : Finset (ZMod p)) (L m : ℕ) : Prop :=
  ∃ (d : ZMod p),d≠0 ∧ ∃ T : Finset (ZMod p),A+T=univ ∧ (T+interval d L).card=m

noncomputable def leastAP (A : Finset (ZMod p)) : ℕ := sInf {m | covers A m}
noncomputable def leastExpansion (A : Finset (ZMod p)) (L : ℕ) : ℕ := sInf {m | attains A L m}

theorem full_interval {d : ZMod p} (nz : d≠0) : interval d p=univ := by
  apply eq_univ_of_card
  rw [interval_card nz le_rfl,ZMod.card]

private theorem full_sum (A : Finset (ZMod p)) (nonempty : A.Nonempty) :
    A+univ=univ := by
  obtain ⟨a,ha⟩ := nonempty
  apply eq_univ_of_forall
  intro x
  exact mem_add.mpr ⟨a,ha,x-a,mem_univ _,by abel⟩

theorem feasible (A : Finset (ZMod p)) (nonempty : A.Nonempty) :
    covers A p := by
  refine ⟨1,one_ne_zero,?_⟩
  rw [full_interval one_ne_zero,full_sum A nonempty]

theorem ap_optimal (A : Finset (ZMod p)) (nonempty : A.Nonempty) : covers A (leastAP A) :=
  Nat.sInf_mem (show ({m | covers A m} : Set ℕ).Nonempty from ⟨p,feasible A nonempty⟩)

theorem ap_le {A : Finset (ZMod p)} {m : ℕ} (ok : covers A m) : leastAP A ≤ m :=
  Nat.sInf_le ok

theorem expansion_optimal (A : Finset (ZMod p)) (nonempty : A.Nonempty) (L : ℕ) :
    attains A L (leastExpansion A L) := by
  have one := feasible A nonempty
  obtain ⟨d,nz,hit⟩ := one
  apply Nat.sInf_mem (s:={m | attains A L m})
  exact ⟨_,d,nz,interval d p,hit,rfl⟩

theorem expansion_le {A : Finset (ZMod p)} {L m : ℕ} (ok : attains A L m) :
    leastExpansion A L ≤ m := Nat.sInf_le ok

theorem positive_ap (A : Finset (ZMod p)) (nonempty : A.Nonempty) : 0 < leastAP A := by
  by_contra! zero
  obtain ⟨d,_,hit⟩ := ap_optimal A nonempty
  rw [show leastAP A=0 by omega] at hit
  exact univ_nonempty.ne_empty (by simpa [interval] using hit.symm)

theorem expansion_le_order (A : Finset (ZMod p)) (nonempty : A.Nonempty) (L : ℕ) :
    leastExpansion A L ≤ p := by
  obtain ⟨d,_,T,_,eq⟩ := expansion_optimal A nonempty L
  rw [←eq]
  simpa [ZMod.card] using card_le_univ (T+interval d L)

#print axioms ap_optimal
#print axioms expansion_optimal
#print axioms expansion_le_order

end Green39ProgressionMinima
