import Green33DenseArcCover
import Green33TranslateOverlap

/-! Labels starting a short nonzero difference in a fixed progression direction. -/
namespace Green33DenseProgressions
open Finset Green33IntervalBlocks Green33TranslateOverlap Green33TailEnergy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Labels starting a positive step of fewer than `R` increments. Steps
which return to the same group element are excluded. -/
def marked (S : Finset G) (d : G) (R : ℕ) :=
  ((range R).filter (fun j => j • d≠0)).biUnion (fun j => starts S (j • d))

theorem marked_card [Fintype G] (S : Finset G) (d : G) (R : ℕ) :
    (marked S d R).card≤R*maxDifference S := by
  let T := (range R).filter (fun j => j • d≠0)
  have each (j : ℕ) (hj : j∈T) : (starts S (j • d)).card≤ maxDifference S := by
    have sub : (starts S (j • d)).card≤diffReps S (j • d) := by
      apply card_le_card_of_injOn (fun x => (x+j • d,x))
      · intro x hx
        obtain ⟨hx,hp⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hx⟩,by simp⟩
      · intro _ _ _ _ h
        exact congrArg Prod.snd h
    exact sub.trans (le_sup (f:=diffReps S) (mem_erase.mpr ⟨(mem_filter.mp hj).2,mem_univ _⟩))
  have h := (card_biUnion_le (s:=T) (t:=fun j => starts S (j • d))).trans (sum_le_sum each)
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ ((card_filter_le ..).trans_eq (card_range _)))

private theorem short_start {S : Finset G} {z d x y : G} {i j R : ℕ}
    (hx : x∈S) (hy : y∈S) (ne : x≠y) (xi : z+i • d=x) (yj : z+j • d=y)
    (ij : i≤j) (gap : j-i<R) : x∈marked S d R := by
  have diff : x+(j-i) • d=y := by
    rw [←xi,←yj,add_assoc,←add_nsmul,Nat.add_sub_of_le ij]
  have nz : (j-i) • d≠0 := by
    intro h
    exact ne (by simpa [h] using diff)
  exact mem_biUnion.mpr ⟨j-i,mem_filter.mpr ⟨mem_range.mpr gap,nz⟩,mem_filter.mpr ⟨hx,diff ▸ hy⟩⟩

/-- At least half the distinct labels in a dense progression start a
short nonzero difference, including when coordinates repeat modulo the order. -/
theorem half_marked (S : Finset G) (z d : G) (L B : ℕ)
    (many : 2≤(S∩cell z d L).card) (dense : L≤B*(S∩cell z d L).card) :
    (S∩cell z d L).card≤2*(marked S d (3*B)∩cell z d L).card := by
  classical
  let J := cell z d L
  let A := S∩J
  let K := marked S d (3*B)
  change 2≤A.card at many
  change L≤B*A.card at dense
  have nonempty := card_pos.mp (show 0<A.card by omega)
  obtain ⟨a,ha⟩ := nonempty
  have leL : 0<L := by
    obtain ⟨i,hi,_⟩ := mem_cell.mp (mem_inter.mp ha).2
    omega
  have bpos : 0<B := Nat.pos_of_mul_pos_right (lt_of_lt_of_le leL dense)
  let pos (x : G) := if h : x∈J then (mem_cell.mp h).choose else 0
  have coord (x : G) (hx : x∈A) : pos x<L ∧ z+pos x • d=x := by
    have hJ := (mem_inter.mp hx).2
    simpa only [pos,dif_pos hJ] using (mem_cell.mp hJ).choose_spec
  have cap : B*A.card≤(A.card/2)*(3*B) := by
    have half : A.card≤(A.card/2)*3 := by omega
    simpa only [Nat.mul_assoc,Nat.mul_comm B A.card] using Nat.mul_le_mul_right B half
  have inj : (A\K).card≤(range (A.card/2)).card := by
    apply card_le_card_of_injOn (fun x => pos x/(3*B))
    · intro x hx
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0<3*B)).mpr
        ((coord x (mem_sdiff.mp hx).1).1.trans_le (dense.trans cap)))
    · intro x hx y hy block
      by_contra ne
      obtain ⟨ax,nx⟩ := mem_sdiff.mp hx
      obtain ⟨ay,ny⟩ := mem_sdiff.mp hy
      obtain ⟨_,xi⟩ := coord x ax
      obtain ⟨_,yj⟩ := coord y ay
      have bound (u v : ℕ) (h : u/(3*B)=v/(3*B)) : v-u<3*B := by
        have eq₁ := Nat.mod_add_div u (3*B)
        have eq₂ := Nat.mod_add_div v (3*B)
        rw [h] at eq₁
        have m₁ := Nat.mod_lt u (by omega : 0<3*B)
        have m₂ := Nat.mod_lt v (by omega : 0<3*B)
        omega
      rcases le_total (pos x) (pos y) with xy|yx
      · exact nx (short_start (mem_inter.mp ax).1 (mem_inter.mp ay).1 ne xi yj xy (bound _ _ block))
      · exact ny (short_start (mem_inter.mp ay).1 (mem_inter.mp ax).1 (Ne.symm ne) yj xi yx (bound _ _ block.symm))
  rw [card_range] at inj
  have cut := card_sdiff_add_card_inter A K
  have sub : A∩K⊆K∩J := by intro x hx; exact mem_inter.mpr ⟨(mem_inter.mp hx).2,(mem_inter.mp (mem_inter.mp hx).1).2⟩
  have c := card_le_card sub
  change A.card≤2*(K∩J).card
  omega

#print axioms marked
#print axioms marked_card
#print axioms half_marked
end Green33DenseProgressions
