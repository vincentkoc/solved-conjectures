import Erdos722BinaryAffineFrames
import Mathlib.Data.Nat.Log

/-! # The number of binary affine flats of each dimension -/
namespace Erdos722.BinaryFlats
open Finset FourPoint
open scoped Classical
noncomputable section
variable {d : ℕ}

theorem whole_closed (d : ℕ) : Closed (univ : Finset (Cube d)) := fun _ _ _ _ _ _ => mem_univ _

def flatClass (d r : ℕ) := (univ : Finset (Finset (Cube d))).filter (fun C => Closed C ∧ C.card=2^r)

theorem frameNumber_pos {m r : ℕ} (room : 2^r≤m) : 0<frameNumber m r := by
  induction r with
  | zero =>
    simp only [pow_zero] at room
    change 0<m
    omega
  | succ r ih =>
    have grow : 2^r<2^(r+1) := by rw [pow_succ];have := Nat.two_pow_pos r;omega
    exact Nat.mul_pos (ih (grow.le.trans room)) (Nat.sub_pos_of_lt (grow.trans_le room))

theorem closed_card_power {C : Finset (Cube d)} (law : Closed C) (ne : C.Nonempty) :
    C.card=2^Nat.log 2 C.card := by
  let r := Nat.log 2 C.card
  have lower : 2^r≤C.card := Nat.pow_log_le_self 2 ne.card_pos.ne'
  apply le_antisymm _ lower
  by_contra! larger
  have pos := Nat.mul_pos (frameNumber_pos lower) (Nat.sub_pos_of_lt larger)
  have hr : (frames C (r+1)).Nonempty := card_pos.mp (by rw [frame_count law,frameNumber];exact pos)
  obtain ⟨l,hl⟩ := hr
  obtain ⟨_,sub,size⟩ := frame_properties law hl
  have le := card_le_card sub
  rw [size] at le
  exact (Nat.lt_pow_succ_log_self (by decide : 1<2) C.card).not_ge le

private theorem fibre_size {r : ℕ} {C : Finset (Cube d)} (hc : C∈flatClass d r) :
    ((frames univ r).filter (fun l => hull l=C)).card=frameNumber (2^r) r := by
  obtain ⟨closed,size⟩ := (mem_filter.mp hc).2
  have eq : (frames univ r).filter (fun l => hull l=C)=frames C r := by
    rw [frame_restriction closed]
    ext l
    simp only [mem_filter]
    apply and_congr_right
    intro hl
    refine ⟨fun eq => eq.subset,fun sub => eq_of_subset_of_card_le sub ?_⟩
    rw [(frame_properties (whole_closed d) hl).2.2,size]
  rw [eq,frame_count closed,size]

/-- Count flats by dividing the number of ambient ordered frames by the
number of ordered frames spanning each flat. -/
def flatNumber (n r : ℕ) := frameNumber n r / frameNumber (2^r) r

theorem flat_class_card (d r : ℕ) : (flatClass d r).card=flatNumber (2^d) r := by
  let F := frames (univ : Finset (Cube d)) r
  have into (l) (h : l∈F) : hull l∈flatClass d r :=
    mem_filter.mpr ⟨mem_univ _,(frame_properties (whole_closed d) h).1,(frame_properties (whole_closed d) h).2.2⟩
  have partition := sum_fiberwise_of_maps_to into (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at partition
  have total : (flatClass d r).card*frameNumber (2^r) r=frameNumber (2^d) r := by
    rw [sum_congr rfl (fun C hc => fibre_size hc),sum_const,nsmul_eq_mul,Nat.cast_id] at partition
    simpa only [F,frame_count (whole_closed d),card_univ,Cube,Fintype.card_fun,ZMod.card,Fintype.card_fin] using partition
  rw [flatNumber,←total,Nat.mul_div_cancel _ (frameNumber_pos le_rfl)]

#print axioms whole_closed
#print axioms flatClass
#print axioms frameNumber_pos
#print axioms closed_card_power
#print axioms flatNumber
#print axioms flat_class_card
end
end Erdos722.BinaryFlats
