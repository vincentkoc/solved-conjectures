import Green33GeometricArmSizes
import Green33IntervalRoundedCells
import Green33IntervalSignatureCount

/-! Enlarging an almost filled interval while preserving a common Fourier cut. -/
open Finset
namespace Green33GeometricCells
open Green33IntervalBlocks
variable {N:ℕ} [NeZero N]

/-- The interval may start anywhere, and its length may depend on both parts. -/
def qualifies (A B:Finset (ZMod N)) (L:ℕ) : Prop :=
  2≤L ∧ ((2*L)∣N ∨ 20000*L≤N) ∧ ∃ a:ZMod N,
    3000*(A.card*B.card)≤3001*L ∧ 2999*L≤3000*(rect A B∩cell a 1 L).card

theorem admissible_le {L:ℕ} (valid:(2*L)∣N ∨ 20000*L≤N) : L≤N := by
  rcases valid with dvd|room
  · have h:=Nat.le_of_dvd (NeZero.pos N) dvd
    omega
  · omega

omit [NeZero N] in
theorem interval_le_inputs {A B:Finset (ZMod N)} {L:ℕ} (h:qualifies A B L) :
    2999*L≤3000*(A.card*B.card) := by
  obtain ⟨_,_,a,_,hits⟩:=h
  have bound : (rect A B∩cell a 1 L).card≤A.card*B.card :=
    (card_le_card inter_subset_left).trans (card_image_le.trans_eq (card_product ..))
  omega

omit [NeZero N] in
theorem nonempty_inputs {A B:Finset (ZMod N)} {L:ℕ} (h:qualifies A B L) :
    0<A.card ∧ 0<B.card := by
  have bound:=interval_le_inputs h
  have long:=h.1
  constructor
  · by_contra! h;rw [Nat.eq_zero_of_le_zero h,zero_mul,mul_zero] at bound;omega
  · by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero,mul_zero] at bound;omega

theorem enlarge_interval {A B C D:Finset (ZMod N)} {L J:ℕ}
    (h:qualifies A B L) (ref:qualifies C D J) (inc:L≤J)
    (left:1000*C.card≤1001*A.card) (right:1000*D.card≤1001*B.card) :
    ∃ a,efficient A B (cell a 1 J) := by
  obtain ⟨_,_,a,load,hits⟩:=h
  obtain ⟨lo,hi⟩:=coarser_cell_counts left right load hits (interval_le_inputs ref) inc
  refine ⟨a,?_⟩
  have subset : cell a 1 L⊆cell a 1 J := image_subset_image (range_mono inc)
  have count : (rect A B∩cell a 1 L).card≤(rect A B∩cell a 1 J).card := by
    apply card_le_card
    intro z hz
    exact mem_inter.mpr ⟨(mem_inter.mp hz).1,subset (mem_inter.mp hz).2⟩
  unfold efficient
  rw [cyclic_cell_card (admissible_le ref.2.1)]
  exact ⟨lo,by omega⟩

/-- A fixed admissible interval length separates the parts in every certified pair. -/
theorem width_cut {ι:Type*} (W:ι→Finset (ZMod N)) {J:ℕ}
    (long:2≤J) (valid:(2*J)∣N ∨ 20000*J≤N) :
    ∃ c:ι→Prop,∀ i j,(∃ a,efficient (W i) (W j) (cell a 1 J)) → (c i ↔ ¬c j) := by
  rcases valid with dvd|room
  · let : NeZero (2*J) := ⟨by omega⟩
    let q := ZMod.castHom dvd (ZMod (2*J))
    refine ⟨fun i=>3/4<‖moment (W i) (phase q.toAddMonoidHom) 1‖,?_⟩
    rintro i j ⟨a,eff⟩
    simpa only [not_lt] using rectangle_cut q.toAddMonoidHom a 1 long q.map_one _ _ eff
  · let χ:=roundedPhase N J
    refine ⟨fun i=>3/4<‖moment (W i) χ 1‖,?_⟩
    rintro i j ⟨a,eff⟩
    rw [not_lt]
    obtain ⟨signal,small⟩:=rounded_cell_spectrum long room a
    have non : (cell a 1 J).Nonempty := by
      apply card_pos.mp;rw [cyclic_cell_card (by omega)];omega
    exact rectangle_cut_of_spectrum χ (fun _=>Circle.norm_coe _) (rounded_add N J)
      _ _ _ non eff signal small

#print axioms interval_le_inputs
#print axioms enlarge_interval
#print axioms width_cut
end Green33GeometricCells
