import WeighingThreeLocalRows

/-! The four rows forced by a clean weight-three neighborhood. -/

set_option pp.fullNames true

namespace WeighingMatrix.ThreeStability

open Finset

variable {α : Type*} [DecidableEq α]

theorem three_cover {x y z : α} {s : Finset α} (hc : s.card=3)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (hx : x∈s) (hy : y∈s) (hz : z∈s) :
    s={x,y,z} := by
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff,hx,hy,hz]
  · simp [hc,hxy,hxz,hyz]

structure Frame {n : ℕ} (W : Square n) (r u v w a b c d : Fin n) : Prop where
  rows : ({r,u,v,w}:Finset _).card=4
  cols : ({a,b,c,d}:Finset _).card=4
  rowR : support W r={a,b,c}
  rowU : support W u={a,b,d}
  rowV : support W v={a,c,d}
  rowW : support W w={b,c,d}
  cleanR : Clean W r
  cleanU : Clean W u
  cleanV : Clean W v
  cleanW : Clean W w
  colA : support W.transpose a={r,u,v}
  colB : support W.transpose b={r,u,w}
  colC : support W.transpose c={r,v,w}

theorem frame_exists {n : ℕ} {W : Square n} (ht : Ternary W) {r : Fin n}
    (hr : Pristine W r) : ∃ u v w a b c d,Frame W r u v w a b c d := by
  obtain ⟨a,b,c,hab,hac,hbc,hR⟩ := card_eq_three.mp (clean_card ht hr.1)
  obtain ⟨u,d,hur,hd,huc,hu,hU⟩ := pair_row ht hr hab hR
  have hs : support W r={a,c,b} := by rw [hR]; ext; simp; tauto
  obtain ⟨v,e,hvr,he,hvb,hv,hV⟩ := pair_row ht hr hac hs
  have hs' : support W r={b,c,a} := by rw [hR]; ext; simp; tauto
  obtain ⟨w,g,hwr,hg,hwa,hw,hW⟩ := pair_row ht hr hbc hs'
  have huv : u≠v := by rintro rfl; exact hvb (by simp [hU])
  have huw : u≠w := by rintro rfl; exact hwa (by simp [hU])
  have hvw : v≠w := by rintro rfl; exact hwa (by simp [hV])
  have hm : (support W u ∩ support W v).Nonempty := ⟨a,by simp [hU,hV]⟩
  have hpair := intersection_two ht hu huv hm
  rw [hU,hV] at hpair
  have hed : e=d := (shared_last hbc hd (by simp only [mem_insert,mem_singleton] at he ⊢; tauto) hpair).symm
  subst e
  have hm' : (support W u ∩ support W w).Nonempty := ⟨b,by simp [hU,hW]⟩
  have hpair' := intersection_two ht hu huw hm'
  have hu' : support W u={b,a,d} := by rw [hU]; ext; simp; tauto
  rw [hu',hW] at hpair'
  have hgd : g=d := (shared_last hac (by simp only [mem_insert,mem_singleton] at hd ⊢; tauto)
    (by simp only [mem_insert,mem_singleton] at hg ⊢; tauto) hpair').symm
  subst g
  have ha : a∈support W r := by simp [hR]
  have hb : b∈support W r := by simp [hR]
  have hc : c∈support W r := by simp [hR]
  have hda : a≠d := by rintro rfl; exact hd (by simp)
  have hdb : b≠d := by rintro rfl; exact hd (by simp)
  have hdc : c≠d := by rintro rfl; exact hd (by simp)
  refine ⟨u,v,w,a,b,c,d,?_,?_,hR,hU,hV,hW,hr.1,hu,hv,hw,?_,?_,?_⟩
  · simp [Ne.symm hur,Ne.symm hvr,Ne.symm hwr,huv,huw,hvw]
  · simp [hab,hac,hbc,hda,hdb,hdc]
  · exact three_cover (clean_card (ternary_transpose ht) (hr.2.1 _ ha))
      (Ne.symm hur) (Ne.symm hvr) huv (row_col.mpr ha)
      (row_col.mpr (by simp [hU])) (row_col.mpr (by simp [hV]))
  · exact three_cover (clean_card (ternary_transpose ht) (hr.2.1 _ hb))
      (Ne.symm hur) (Ne.symm hwr) huw (row_col.mpr hb)
      (row_col.mpr (by simp [hU])) (row_col.mpr (by simp [hW]))
  · exact three_cover (clean_card (ternary_transpose ht) (hr.2.1 _ hc))
      (Ne.symm hvr) (Ne.symm hwr) hvw (row_col.mpr hc)
      (row_col.mpr (by simp [hV])) (row_col.mpr (by simp [hW]))

#print axioms WeighingMatrix.ThreeStability.frame_exists

end WeighingMatrix.ThreeStability
