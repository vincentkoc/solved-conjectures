import Green51PairedSlopeCoordinates

/-! # Four short slope lists for a forbidden set and a target sum -/

open scoped Pointwise

open Finset Green51ExactMasks
open scoped Classical Pointwise

namespace Green51RepeatedAxes

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def displacements (D : Finset (K × K)) (z : K × K) := D ∪ D.image (fun d => z-d)

def badSlopes (D : Finset (K × K)) (z : K × K) : Finset K :=
  let T := displacements D z
  T.image (fun v => v.2/v.1) ∪ T.image (fun v => v.2/v.1-1)

theorem bad_card (D : Finset (K × K)) (z : K × K) : (badSlopes D z).card ≤ 4*D.card := by
  let T := displacements D z
  have a : T.card ≤ 2*D.card := by
    have u := card_union_le D (D.image fun d => z-d)
    exact u.trans (by have h : (D.image fun d => z-d).card ≤ D.card := card_image_le;omega)
  have u := card_union_le (T.image fun v => v.2/v.1) (T.image fun v => v.2/v.1-1)
  have l : (T.image fun v => v.2/v.1).card ≤ T.card := card_image_le
  have r : (T.image fun v => v.2/v.1-1).card ≤ T.card := card_image_le
  exact u.trans (by omega)

theorem ratio_of_line {v : K × K} (nz : v ≠ 0) {s : K} (h : v ∈ line s) : v.2/v.1=s := by
  have eq : v.2=s*v.1 := sub_eq_zero.mp (mem_filter.mp h).2
  have first : v.1 ≠ 0 := by
    intro h0
    exact nz (Prod.ext h0 (by change v.2=0;simpa only [h0,mul_zero] using eq))
  exact (div_eq_iff first).mpr eq

theorem good_split (D : Finset (K × K)) (zero : 0 ∉ D) {z : K × K} (allow : z ∉ D) {s : K}
    (ok : s ∉ badSlopes D z) : ∀ v ∈ line s ∪ line (s+1),
      first s z + v ∉ D ∧ second s z + v ∉ D := by
  have safe {v : K × K} (hv : v ∈ displacements D z) : v ∉ line s ∧ v ∉ line (s+1) := by
    have nz : v ≠ 0 := by
      intro eq
      rcases mem_union.mp hv with hd | h
      · exact zero (eq ▸ hd)
      · obtain ⟨d,hd,zv⟩ := mem_image.mp h
        exact allow ((sub_eq_zero.mp (zv.trans eq)).symm ▸ hd)
    refine ⟨fun hit => ok (mem_union_left _ (mem_image.mpr ⟨v,hv,ratio_of_line nz hit⟩)),?_⟩
    intro hit
    exact ok (mem_union_right _ (mem_image.mpr ⟨v,hv,by rw [ratio_of_line nz hit];ring⟩))
  have one {p q v : K × K} {i j : K} (sum : p+q=z) (hp : p ∈ line i) (hq : q ∈ line j)
      (hv : v ∈ line i ∨ v ∈ line j)
      (avoid : ∀ d ∈ D,d ∉ line i ∧ z-d ∉ line j) : p+v ∉ D := by
    intro h
    obtain ⟨lo,hi⟩ := avoid _ h
    rcases hv with vi | vj
    · exact lo (mem_filter.mpr ⟨mem_univ _,by rw [map_add,(mem_filter.mp hp).2,(mem_filter.mp vi).2,zero_add]⟩)
    · apply hi
      have diff : z-(p+v)=q-v := by rw [←sum];abel
      exact mem_filter.mpr ⟨mem_univ _,by rw [diff,map_sub,(mem_filter.mp hq).2,(mem_filter.mp vj).2,sub_self]⟩
  intro v hv
  obtain ⟨lo,hi,eq⟩ := split_coordinate s z
  have both (d : K × K) (h : d ∈ D) := And.intro (safe (mem_union_left _ h))
    (safe (mem_union_right _ (mem_image_of_mem (fun a => z-a) h)))
  exact ⟨one eq lo hi (mem_union.mp hv) (fun d h => ⟨(both d h).1.1,(both d h).2.2⟩),
    one ((add_comm _ _).trans eq) hi lo (mem_union.mp hv).symm
      (fun d h => ⟨(both d h).1.2,(both d h).2.1⟩)⟩

end Green51RepeatedAxes

#print axioms Green51RepeatedAxes.bad_card
#print axioms Green51RepeatedAxes.ratio_of_line
#print axioms Green51RepeatedAxes.good_split
