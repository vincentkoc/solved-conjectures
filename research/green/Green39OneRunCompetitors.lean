import Green39ProgressionMinima
import Green39NestedDilation
import Green39CanonicalErodedCover

/-! # Competing against single progressions in the interval expansion problem -/

open Finset Green39ProgressionErosion Green39ProgressionMinima Green39OneEndedCyclicSet
open scoped Classical Pointwise

namespace Green39OneRunCompetitors

variable {p : ℕ} [Fact p.Prime]

theorem interval_bound (A : Finset (ZMod p)) (ne : A.Nonempty) {L : ℕ} (lp : 0 < L) :
    leastExpansion A L ≤ leastAP A+(L-1) := by
  let m := leastAP A
  obtain ⟨d,nz,full⟩ := ap_optimal A ne
  have le := expansion_le (A:=A) (L:=L) (show attains A L ((interval d m)+(interval d L)).card from
    ⟨d,nz,interval d m,full,rfl⟩)
  have compose := Green39NestedDilation.compose d (positive_ap A ne) (L-1)
  rw [Nat.sub_add_cancel lp] at compose
  rw [show m=leastAP A from rfl,compose] at le
  apply le.trans
  exact (card_image_le (f:=fun i : ℕ => i • d) (s:=range (leastAP A+(L-1)))).trans_eq (card_range _)

private theorem translate_cover {A E B : Finset (ZMod p)} (z : ZMod p)
    (eq : E=B.image (fun b => z+b)) (full : A+E=univ) : A+B=univ := by
  apply eq_univ_of_forall
  intro y
  obtain ⟨a,ha,e,he,rel⟩ := mem_add.mp (show z+y∈A+E from full ▸ mem_univ _)
  rw [eq] at he
  obtain ⟨b,hb,rfl⟩ := mem_image.mp he
  refine mem_add.mpr ⟨a,ha,b,hb,?_⟩
  apply add_left_cancel (a:=z)
  calc
    z+(a+b)=a+(z+b) := by abel
    _ = _ := rel

theorem proper_one (A T : Finset (ZMod p)) {d : ZMod p} (nz : d≠0) {L : ℕ} (lp : 0 < L)
    (full : A+T=univ) (proper : T+interval d L≠univ) (few : (ends (T+interval d L) d).card ≤ 1) :
    leastAP A+(L-1) ≤ (T+interval d L).card ∧
      ∃ z : ZMod p, erosion (T+interval d L) d L=(interval (-d) (erosion (T+interval d L) d L).card).image (fun x => z+x) := by
  let U := T+interval d L
  let E := erosion U d L
  have nt : T.Nonempty := by
    by_contra! empty
    rw [empty,add_empty] at full;exact univ_nonempty.ne_empty full.symm
  have en : E.Nonempty := nt.mono (subset T d lp)
  have eu : E⊆U := sdiff_subset
  have ep : E≠univ := fun h => proper (eq_univ_of_forall fun x => eu (h ▸ mem_univ x))
  have part := (ends_erosion T d lp).trans few
  obtain ⟨z,eq⟩ := interval_form E en ep nz part
  refine ⟨?_,z,eq⟩
  have cover := translate_cover z eq (Green39CanonicalErodedCover.covering T A d lp full)
  have amin := ap_le (show covers A E.card from ⟨-d,neg_ne_zero.mpr nz,cover⟩)
  obtain ⟨x,hx⟩ := en
  obtain ⟨j,_,edge⟩ := reach U proper nz (eu hx)
  have pos : 0 < (ends U d).card := card_pos.mpr ⟨_,edge⟩
  have one : (ends U d).card=1 := by change (ends U d).card ≤ 1 at few;omega
  have sz := Green39ProgressionErosion.card T d L
  change E.card+(ends U d).card*(L-1)=U.card at sz
  rw [one,one_mul] at sz
  exact (Nat.add_le_add_right amin _).trans_eq sz

#print axioms interval_bound
#print axioms proper_one

end Green39OneRunCompetitors
