import Green32DilateGapArcs

/-! # Disjoint windows in one direction and a short net of starting points -/

namespace Green32DisjointArcTiling

open Finset Green32DilateGapArcs

variable {p : ℕ} [Fact p.Prime]

def tile (d : ZMod p) (step L j : ℕ) := arc d (d*((j*step:ℕ):ZMod p)) L

theorem cast_eq {x y : ℕ} (hx : x<p) (hy : y<p) (eq : (x:ZMod p)=(y:ZMod p)) : x=y := by
  have v := congrArg ZMod.val eq
  simpa only [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] using v

theorem size (d a : ZMod p) (nz : d≠0) {L : ℕ} (fit : L≤p) :
    (arc d a L).card=L := by
  rw [arc,card_image_of_injOn,card_range]
  intro x hx y hy eq
  simp only [mem_coe,mem_range] at hx hy
  exact cast_eq (hx.trans_le fit) (hy.trans_le fit) (mul_left_cancel₀ nz (add_left_cancel eq))

theorem in_tile (d : ZMod p) (step L j : ℕ) (v : ZMod p) :
    v ∈ tile d step L j ↔ ∃ u<L, d*((j*step+u:ℕ):ZMod p)=v := by
  simp only [tile,arc,mem_image,mem_range,Nat.cast_add,mul_add]

omit [Fact p.Prime] in
theorem before_end {L j u : ℕ} (hj : j < p/L) (hu : u<L) : j*L+u<p := by
  have a := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hj)
  have b := Nat.div_mul_le_self p L
  rw [Nat.succ_mul] at a
  omega

theorem disjoint (d : ZMod p) (nz : d≠0) {L i j : ℕ} (hi : i<p/L) (hj : j<p/L)
    (ne : i≠j) : Disjoint (tile d L L i) (tile d L L j) := by
  apply disjoint_left.mpr
  intro v vi vj
  obtain ⟨x,hx,ex⟩ := (in_tile ..).mp vi
  obtain ⟨y,hy,ey⟩ := (in_tile ..).mp vj
  have eq := cast_eq (before_end hi hx) (before_end hj hy) (mul_left_cancel₀ nz (ex.trans ey.symm))
  rcases lt_or_gt_of_ne ne with lt|gt
  · have b := Nat.mul_le_mul_right L (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at b; omega
  · have b := Nat.mul_le_mul_right L (Nat.succ_le_of_lt gt)
    rw [Nat.succ_mul] at b; omega

theorem net (d a : ZMod p) (nz : d≠0) {K : ℕ} (pos : 0<K) (L : ℕ) :
    ∃ j ∈ range (p/K+2),tile d K L j ⊆ arc d a (L+K) := by
  let x := (a/d).val
  have xp : x<p := ZMod.val_lt _
  let j := x/K+1
  have start : x ≤ j*K ∧ j*K ≤ x+K := by
    have eq := Nat.mod_add_div x K
    have rem := Nat.mod_lt x pos
    dsimp [j];rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (x/K) K];omega
  refine ⟨j,mem_range.mpr ?_,?_⟩
  · have : x/K ≤ p/K := Nat.div_le_div_right xp.le
    dsimp [j];omega
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := (in_tile ..).mp hv
    apply mem_image.mpr
    refine ⟨j*K-x+u, mem_range.mpr (by omega),?_⟩
    have offset : d*(x:ZMod p)=a := by dsimp [x]; rw [ZMod.natCast_zmod_val]; field_simp
    rw [←offset]
    simp only [Nat.cast_add,←mul_add]
    congr 1
    have eq : x+(j*K-x+u)=j*K+u := by omega
    simpa only [Nat.cast_add] using congrArg (fun v : ℕ => (v:ZMod p)) eq

end Green32DisjointArcTiling

#print axioms Green32DisjointArcTiling.disjoint
#print axioms Green32DisjointArcTiling.net
