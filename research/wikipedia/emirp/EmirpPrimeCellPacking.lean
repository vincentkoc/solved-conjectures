import EmirpOrientationRectangles

/-! Distinct prefix rectangles contain disjoint sets of primes. -/
namespace Emirp.Orientation
open Finset

noncomputable def cell (u v H : ℕ) : Finset ℕ := by
  classical
  exact (Ico (u*H) ((u+1)*H)).filter fun p => p.Prime ∧ reverse10 p/H=v

theorem mem_cell {n u v H : ℕ} (pos : 0<H) :
    n∈cell u v H ↔ n.Prime ∧ n/H=u ∧ reverse10 n/H=v := by
  classical
  simp only [cell,mem_filter,mem_Ico]
  constructor
  · rintro ⟨⟨lo,hi⟩,pr,rev⟩
    have l := (Nat.le_div_iff_mul_le pos).2 lo
    have t := (Nat.div_lt_iff_lt_mul pos).2 hi
    exact ⟨pr,by omega,rev⟩
  · rintro ⟨pr,eq,rev⟩
    exact ⟨⟨(Nat.le_div_iff_mul_le pos).1 eq.ge,(Nat.div_lt_iff_lt_mul pos).1 (by omega)⟩,pr,rev⟩

theorem rectangle_sum_le (S : Finset (ℕ × ℕ)) (P : ℕ → Prop) (U V H A B : ℕ) (hH : 0<H)
    (cover : ∀ z∈S, ∀ n, n∈cell (U+z.1) (V+z.2) H → n∈Ico A B ∧ P n) :
    ∑ z∈S, (cell (U+z.1) (V+z.2) H).card ≤ block P A B := by
  classical
  let f (z : ℕ×ℕ) := cell (U+z.1) (V+z.2) H
  have dis : (S:Set (ℕ×ℕ)).PairwiseDisjoint f := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    intro n ha hb
    obtain ⟨_,la,ra⟩ := (mem_cell hH).mp ha
    obtain ⟨_,lb,rb⟩ := (mem_cell hH).mp hb
    exact ne (Prod.ext (Nat.add_left_cancel (la.symm.trans lb)) (Nat.add_left_cancel (ra.symm.trans rb)))
  have inc : S.biUnion f ⊆ (Ico A B).filter fun n => n.Prime ∧ P n := by
    intro n hn
    obtain ⟨z,hz,mem⟩ := mem_biUnion.mp hn
    obtain ⟨win,p⟩ := cover z hz n mem
    exact mem_filter.mpr ⟨win,((mem_cell hH).mp mem).1,p⟩
  simpa only [card_biUnion dis, f,block] using card_le_card inc

theorem card_cell (u v H : ℕ) : (cell u v H).card =
    block (fun n => reverse10 n/H=v) (u*H) ((u+1)*H) := by
  classical
  unfold cell block
  apply congrArg Finset.card
  ext n
  simp

theorem cell_limit (ap : ProgressionCounts) {u v r : ℕ}
    (lo : 10^r≤u) (hi : u<10^(r+1)) (vhi : v<10^(r+1))
    (unit : (flip (r+1) v).Coprime (10^(r+1))) :
    Filter.Tendsto (fun h : ℕ => ((cell u v (10^h)).card:ℝ)*Real.log (10^h:ℕ)/(10^h:ℕ))
      Filter.atTop (nhds (1/((10^(r+1):ℕ).totient:ℝ))) := by
  simpa only [card_cell] using rectangular_limit (u:=u) (v:=v) (r:=r) ap lo hi vhi unit

#print axioms Emirp.Orientation.mem_cell
#print axioms Emirp.Orientation.rectangle_sum_le
#print axioms Emirp.Orientation.cell_limit

end Emirp.Orientation
