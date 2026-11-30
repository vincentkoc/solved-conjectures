import Green39OneRunCompetitors

/-! # A deterministic certificate for exact interval-expansion rigidity -/

open Finset Green39ProgressionErosion Green39ProgressionMinima Green39OneRunCompetitors
open scoped Pointwise

namespace Green39IntervalRigidityCertificate

variable {p : ℕ} [Fact p.Prime]

/-- A competing thickening with more than one end can be improved by a single progression. -/
theorem one_end (A T : Finset (ZMod p)) {d : ZMod p} (nz : d≠0)
    {s L : ℕ} (sp : 0 < s) (sL : s ≤ L) (room : leastAP A+2*s ≤ leastExpansion A s+L)
    (full : A+T=univ) (competitive : (T+interval d L).card ≤ leastAP A+(L-1)) :
    (ends (T+interval d L) d).card ≤ 1 := by
  by_contra! many
  have two : 2 ≤ (ends (T+interval d L) d).card := by omega
  have lower := expansion_le (show attains A s (T+interval d s).card from ⟨d,nz,T,full,rfl⟩)
  have loss := Green39NestedDilation.loss T d sp (L-s)
  rw [Nat.add_sub_of_le sL] at loss
  have paid := Nat.mul_le_mul_right (L-s) two
  omega

theorem exact_minimum (A : Finset (ZMod p)) (ne : A.Nonempty)
    {s L : ℕ} (sp : 0 < s) (sL : s ≤ L) (room : leastAP A+2*s ≤ leastExpansion A s+L) :
    leastExpansion A L=min p (leastAP A+(L-1)) := by
  have lp : 0 < L := sp.trans_le sL
  have upper := interval_bound A ne lp
  have order := expansion_le_order A ne L
  apply le_antisymm (le_min order upper)
  obtain ⟨d,nz,T,full,win⟩ := expansion_optimal A ne L
  by_cases saturated : T+interval d L=univ
  · rw [saturated,card_univ,ZMod.card] at win
    rw [←win];exact min_le_left ..
  · have few := one_end A T nz sp sL room full (win.le.trans upper)
    exact (min_le_right ..).trans ((proper_one A T nz lp full saturated few).1.trans_eq win)

theorem optimizer (A T : Finset (ZMod p)) (ne : A.Nonempty) {d : ZMod p} (nz : d≠0)
    {s L : ℕ} (sp : 0 < s) (sL : s ≤ L) (room : leastAP A+2*s ≤ leastExpansion A s+L)
    (full : A+T=univ) (proper : T+interval d L≠univ)
    (optimal : (T+interval d L).card=leastExpansion A L) :
    (ends (T+interval d L) d).card=1 ∧
      (erosion (T+interval d L) d L).card=leastAP A ∧
      ∃ z : ZMod p,erosion (T+interval d L) d L=(interval (-d) (leastAP A)).image (fun x => z+x) := by
  have lp : 0 < L := sp.trans_le sL
  have high := optimal.le.trans (interval_bound A ne lp)
  have few := one_end A T nz sp sL room full high
  obtain ⟨lb,z,shape⟩ := proper_one A T nz lp full proper few
  have nt : T.Nonempty := by
    by_contra! empty;rw [empty,add_empty] at full;exact univ_nonempty.ne_empty full.symm
  have non := nt.mono (subset T d lp)
  obtain ⟨x,hx⟩ := non
  have xu : x∈T+interval d L := (mem_sdiff.mp hx).1
  obtain ⟨j,_,h⟩ := Green39OneEndedCyclicSet.reach _ proper nz xu
  have edge : 0 < (ends (T+interval d L) d).card := card_pos.mpr ⟨_,h⟩
  have e : (ends (T+interval d L) d).card=1 := by omega
  have eq := Green39ProgressionErosion.card T d L
  rw [e,one_mul] at eq
  have id : (erosion (T+interval d L) d L).card=leastAP A := by omega
  exact ⟨e,id,z,id ▸ shape⟩

#print axioms exact_minimum
#print axioms optimizer

end Green39IntervalRigidityCertificate
