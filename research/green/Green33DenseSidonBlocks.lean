import Green33DenseSidonDigits
import Green33TranslateOverlap

/-! The separated two-label blocks give a Sidon set in every sufficiently large cyclic group. -/
namespace Green33DenseProgressions.Sharp
open Finset Green33TranslateOverlap Green33TailEnergy
variable {B N : ℕ} [NeZero N]

/-- Block `i` has its centre and its centre plus `i`. -/
def labels (B N : ℕ) : Finset (ZMod N) :=
  (Icc 1 B).biUnion (fun i => {(center B i : ZMod N),((center B i+i : ℕ):ZMod N)})

theorem labels_card (B N : ℕ) : (labels B N).card≤2*B := by
  calc
    _ ≤ ∑ i∈Icc 1 B,({(center B i : ZMod N),((center B i+i : ℕ):ZMod N)} : Finset _).card := card_biUnion_le
    _ ≤ ∑ _i∈Icc 1 B,2 := sum_le_sum (fun _ _ => card_le_two)
    _ = _ := by simp [Nat.card_Icc,mul_comm]

omit [NeZero N] in
theorem label_mem {i a : ℕ} (hi : i∈Icc 1 B) (offset : a=0 ∨ a=i) :
    ((center B i+a : ℕ):ZMod N)∈labels B N := by
  apply mem_biUnion.mpr
  refine ⟨i,hi,?_⟩
  rcases offset with rfl|rfl <;> simp

omit [NeZero N] in
private theorem label_val (room : 2*(center B B+2*B+1)≤N)
    {x : ZMod N} (hx : x∈labels B N) :
    ∃ i≤B,∃ a,(a=0 ∨ a=i) ∧ x.val=center B i+a := by
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  have im := (mem_Icc.mp hi).2
  have cm := center_mono B im
  obtain eq|eq := mem_insert.mp hx
  · rw [eq,ZMod.val_natCast_of_lt (by omega)]
    exact ⟨i,im,0,Or.inl rfl,by simp⟩
  · rw [mem_singleton.mp eq,ZMod.val_natCast_of_lt (by omega)]
    exact ⟨i,im,i,Or.inr rfl,rfl⟩

omit [NeZero N] in
private theorem val_sum (room : 2*(center B B+2*B+1)≤N)
    {x y : ZMod N} (hx : x∈labels B N) (hy : y∈labels B N) :
    (x+y).val=x.val+y.val := by
  obtain ⟨i,hi,a,ha,eq⟩ := label_val room hx
  obtain ⟨j,hj,b,hb,eq'⟩ := label_val room hy
  have := center_mono B hi
  have := center_mono B hj
  exact ZMod.val_add_of_lt (by omega)

theorem sidon_labels (room : 2*(center B B+2*B+1)≤N) :
    maxDifference (labels B N)≤1 := by
  apply Finset.sup_le
  intro t ht
  have nonzero := (mem_erase.mp ht).1
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  obtain ⟨hq,h'⟩ := mem_filter.mp hq
  obtain ⟨px,py⟩ := mem_product.mp hp
  obtain ⟨qx,qy⟩ := mem_product.mp hq
  have sum : p.1+q.2=q.1+p.2 := by grind
  have vals := congrArg ZMod.val sum
  rw [val_sum room px qy,val_sum room qx py] at vals
  obtain ⟨i,hi,a,ha,px'⟩ := label_val room px
  obtain ⟨j,hj,b,hb,qy'⟩ := label_val room qy
  obtain ⟨u,hu,c,hc,qx'⟩ := label_val room qx
  obtain ⟨v,hv,e,he,py'⟩ := label_val room py
  rw [px',qy',qx',py'] at vals
  rcases unique_labels hi hj hu hv ha hb hc he vals with direct|swap
  · exact Prod.ext (ZMod.val_injective N (px'.trans (direct.1.trans qx'.symm)))
      (ZMod.val_injective N (py'.trans (direct.2.symm.trans qy'.symm)))
  · have same := ZMod.val_injective N (px'.trans (swap.1.trans py'.symm))
    exact (nonzero (by rw [←h,same,sub_self])).elim

#print axioms labels
#print axioms labels_card
#print axioms label_mem
#print axioms sidon_labels
end Green33DenseProgressions.Sharp
